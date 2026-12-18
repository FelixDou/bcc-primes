import ThmCofDefs

/-!
# Pins for ThmCof (the goal's order of work, step 2). Statements only; no proofs.

Imports the frozen `ThmCofDefs` (namespace `ThmCof`) by name, and through it `Cof2Defs` (`Cof2.Lw`), `TypeIDefs`
(`TypeI.av`), `RoughDefs` (`Rough.cZ`), `MsDefs` (`ArcsMS.RZ`) and `DirtyDefs` (`Dirty.Data`, `Dirty.P`). Closed
`Prop`s only: no new definition, no proof. Every name below is frozen or Mathlib's:
`ThmCof.Sh X ξ G ν x h = ∑_a [x < av a * h - ν ≤ 2x] ξ (av a) * G (av a * h - ν).toNat`, the sum over the tuples
`a : (i : Fin X.K) → {p // p ∈ Dirty.P X i}`, `Dirty.P X i = (X.band i).filter Nat.Prime`, `TypeI.av a = ∏ i, a i`;
`Cof2.Lw w n = Rough.cZ w * ArcsMS.RZ w n`, `Rough.cZ Z = ∏_{p ∈ (Icc 1 ⌊Z⌋₊).filter Prime} p/(p-1)`,
`ArcsMS.RZ Z d = 1` if every `p ∈ d.primeFactors` has `Z < p`, else `0`.

* `ShHigh` : `S_h = 0` for `h > ⌊2x⌋₊ + |ν|`, for EVERY real `x` (the goal has `x ≥ 0`; for `x ≤ 0` the window
 `(x, 2x]` is empty, so the hypothesis is dropped).
* `ShZero` : `S_0 = 0` when `x ≥ |ν|` (the goal's form), and exactly: `S_0 = 0` unless `x < -ν ≤ 2x`.
* `ShOne` : for `X` with `X.K = 1` and its one band `{p}`, `p` prime:
 `S_h = ξ(p) G((p h - ν).toNat)` if `x < p h - ν ≤ 2x` (real arithmetic), and `0` otherwise; and such `X` exist.
* `LwPin` : for `n ≥ 1`, `Λ_w(n) = cZ(w)` when every prime factor of `n` exceeds `w`, and `0` otherwise;
 `Λ_w(0) = cZ(w)` (Mathlib's `Nat.primeFactors 0 = ∅`); `cZ(w) ≥ 1`, so the two cases differ; `cZ(5) = 15/4`.
* `StartCons` : `StartBands` with `t_i = i` (the first `K` bands) is consistent: for every `K`, every `c` with
 `8c ≥ 1` (the goal has `c ≥ 2`) and every `w1 ≥ 0` (the goal has `w1 > 0`) with `c (8c)^(K-1) w1 ≤ L^θ` there
 is `X` with `X.K = K`, `StartBands X c θ x w1` and `X.w i = w1 (8c)^i`; and conversely, for `K ≥ 1`, any `X`
 with `X.K = K` and `StartBands X c θ x w1` has `c (8c)^(K-1) w1 ≤ L^θ`. (At `K = 0` the natural subtraction
 makes the hypothesis `c w1 ≤ L^θ`.)
* `DefsPins` : readings of the `ThmCofDefs` definitions that the five pins above leave open.
 (d1) `Sh` on `X` with `X.K = 2` and bands `{2, 3, 4}`, `{5, 7}` (`Dirty.P` drops `4`; tuples `(2,5)`, `(2,7)`,
 `(3,5)`, `(3,7)`, products `10, 14, 15, 21`), for all `ξ`, `G`: at `ν = -1`, `x = 11`, `h = 1` the arguments
 `a + 1` are `11, 15, 16, 22` and `11 = x` is excluded, `22 = 2x` included:
 `S_1 = ξ(14) G(15) + ξ(15) G(16) + ξ(21) G(22)`; at `ν = 3`, `x = 25/2`, `h = 2` the arguments `2a - 3` are
 `17, 25, 27, 39`: `S_2 = ξ(10) G(17) + ξ(14) G(25)`; and such `X` exist.
 (d2) `ThmCof.MultD`: the constant `1` and Mathlib's `μ` are `MultD`, `μ(p) = -1` for every prime `p` (so the
 hypotheses on `g` in `Low1Body` and `Std1Body` are satisfiable), `μ(4) ≠ μ(2) μ(2)` (multiplicative, not
 completely multiplicative), and `n ↦ n` (the bound), `n ↦ 1_{n ≤ 3}` (multiplicativity: `f 6 = 0 ≠ f 2 f 3`) and
 `0` (`f 1 = 1`) are not `MultD`.
 (d3) `ThmCof.StartBands`: with `c = 2`, `w1 = 1` (so `8c = 16`), `X.K = 2`, `X.w = (16, 16^3)` (`t = (1, 3)`: the
 subset `T` need not contain the first band and may skip bands) and the band formula, `StartBands` holds when
 `2 · 16^3 ≤ L^θ`; with `X.w = (16, 1)` (`t` would decrease) it fails for every `θ`, `x`; both kinds of `X` exist.
 (d4) The range of the `h`-sum of `Body1`, `Body2`, `Low1Body`, `Low2Body`, `Std1Body`, `Std2Body` at a
 non-integer `x` and a negative `ν`: `Icc 1 (⌊2 * (7/2)⌋₊ + |-2|) = Icc 1 9`.
-/

namespace ThmCofPins

open Finset

/-- `S_h = 0` for `h > ⌊2x⌋₊ + |ν|`, for every real `x`. -/
def ShHigh : Prop :=
  ∀ (X : Dirty.Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ),
    ⌊2 * x⌋₊ + ν.natAbs < h → ThmCof.Sh X ξ G ν x h = 0

/-- `S_0 = 0` when `x ≥ |ν|`; exactly, `S_0 = 0` unless `x < -ν ≤ 2x`. -/
def ShZero : Prop :=
  (∀ (X : Dirty.Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ),
    (ν.natAbs : ℝ) ≤ x → ThmCof.Sh X ξ G ν x 0 = 0) ∧
  (∀ (X : Dirty.Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ),
    ¬ (x < ((-ν : ℤ) : ℝ) ∧ ((-ν : ℤ) : ℝ) ≤ 2 * x) → ThmCof.Sh X ξ G ν x 0 = 0)

/-- One band `{p}`, `p` prime: `S_h = ξ(p) G(p h - ν)` if `x < p h - ν ≤ 2x`, and `0` otherwise; such `X` exist. -/
def ShOne : Prop :=
  (∀ (X : Dirty.Data) (p : ℕ), X.K = 1 → p.Prime → (∀ i : Fin X.K, X.band i = {p}) →
    ∀ (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ),
      ThmCof.Sh X ξ G ν x h =
        if x < (p : ℝ) * (h : ℝ) - (ν : ℝ) ∧ (p : ℝ) * (h : ℝ) - (ν : ℝ) ≤ 2 * x then
          ξ p * G (((p : ℤ) * (h : ℤ) - ν).toNat)
        else 0) ∧
  (∀ p : ℕ, ∃ X : Dirty.Data, X.K = 1 ∧ ∀ i : Fin X.K, X.band i = {p})

open Classical in
/-- For `n ≥ 1`: `Λ_w(n) = cZ(w)` when every prime factor of `n` exceeds `w`, and `0` otherwise. `Λ_w(0) = cZ(w)`;
`cZ(w) ≥ 1`; `cZ(5) = 15/4`. -/
def LwPin : Prop :=
  (∀ (w : ℝ) (n : ℕ), 1 ≤ n →
    Cof2.Lw w n = if ∀ p : ℕ, p.Prime → p ∣ n → w < (p : ℝ) then Rough.cZ w else 0) ∧
  (∀ w : ℝ, Cof2.Lw w 0 = Rough.cZ w) ∧
  (∀ w : ℝ, 1 ≤ Rough.cZ w) ∧
  Rough.cZ 5 = 15 / 4

/-- `StartBands` with `t_i = i` is consistent exactly when `c (8c)^(K-1) w1 ≤ L^θ` (for `8c ≥ 1`, `w1 ≥ 0`). -/
def StartCons : Prop :=
  (∀ (K : ℕ) (c θ x w1 : ℝ), 1 ≤ 8 * c → 0 ≤ w1 → c * (8 * c) ^ (K - 1) * w1 ≤ Real.log x ^ θ →
    ∃ X : Dirty.Data, X.K = K ∧ ThmCof.StartBands X c θ x w1 ∧
      ∀ i : Fin X.K, X.w i = w1 * (8 * c) ^ (i : ℕ)) ∧
  (∀ (K : ℕ) (c θ x w1 : ℝ) (X : Dirty.Data), 1 ≤ 8 * c → 0 ≤ w1 → 1 ≤ K → X.K = K →
    ThmCof.StartBands X c θ x w1 → c * (8 * c) ^ (K - 1) * w1 ≤ Real.log x ^ θ)

/-- Readings of `Sh`, `MultD`, `StartBands` and of the range of the `h`-sum that the five pins above leave open. -/
def DefsPins : Prop :=
  (∀ (X : Dirty.Data) (ξ G : ℕ → ℂ), X.K = 2 →
    (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 3, 4} else {5, 7}) →
    ThmCof.Sh X ξ G (-1) 11 1 = ξ 14 * G 15 + ξ 15 * G 16 + ξ 21 * G 22 ∧
    ThmCof.Sh X ξ G 3 (25 / 2) 2 = ξ 10 * G 17 + ξ 14 * G 25) ∧
  (∃ X : Dirty.Data, X.K = 2 ∧ ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 3, 4} else {5, 7}) ∧
  ThmCof.MultD (fun _ : ℕ => (1 : ℂ)) ∧
  ThmCof.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) ∧
  (∀ p : ℕ, p.Prime → ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1) ∧
  ((ArithmeticFunction.moebius 4 : ℤ) : ℂ) ≠
    ((ArithmeticFunction.moebius 2 : ℤ) : ℂ) * ((ArithmeticFunction.moebius 2 : ℤ) : ℂ) ∧
  ¬ ThmCof.MultD (fun n : ℕ => (n : ℂ)) ∧
  ¬ ThmCof.MultD (fun n : ℕ => if n ≤ 3 then (1 : ℂ) else 0) ∧
  ¬ ThmCof.MultD (fun _ : ℕ => (0 : ℂ)) ∧
  (∀ (X : Dirty.Data) (θ x : ℝ), X.K = 2 → (∀ i : Fin X.K, X.w i = 16 ^ (2 * (i : ℕ) + 1)) →
    (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
    2 * 16 ^ 3 ≤ Real.log x ^ θ → ThmCof.StartBands X 2 θ x 1) ∧
  (∀ (X : Dirty.Data) (θ x : ℝ), X.K = 2 → (∀ i : Fin X.K, X.w i = 16 ^ (1 - (i : ℕ))) →
    ¬ ThmCof.StartBands X 2 θ x 1) ∧
  (∃ X : Dirty.Data, X.K = 2 ∧ (∀ i : Fin X.K, X.w i = 16 ^ (2 * (i : ℕ) + 1)) ∧
    ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∃ X : Dirty.Data, X.K = 2 ∧ ∀ i : Fin X.K, X.w i = 16 ^ (1 - (i : ℕ))) ∧
  (∀ (x : ℝ) (ν : ℤ), x = 7 / 2 → ν = -2 → Icc 1 (⌊2 * x⌋₊ + ν.natAbs) = Icc 1 9)

end ThmCofPins
