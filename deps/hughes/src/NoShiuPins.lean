import NoShiuDefs
import CofPlan

/-!
# NoShiuPins: the three pins of NoShiu (goal, order of work, step 2). Statements only; no proofs.

Imports by name the frozen `NoShiuDefs` (namespace `NoShiu`, sha256 160b37a1...) and the frozen `CofPlan`
(namespace `CofPlan`, sha256 18fd6324...), and through them the frozen `CofDefs` and its chain (`Dirty.Data`,
`Dirty.P`, `EngineEnd.Tup`, `EngineEnd.aval`). Closed `Prop`s only: no new definition, no proof.

* `MainImp` : `NoShiu.Main → Cof.Main`. Deleting the hypothesis `Cof.ShiuTau3` weakens nothing.
* `WXValues` : `CofPlan.WX` on one explicit two-band family: `K = 2`, band `0` is `{2, 3}`, band `1` is `{5, 7}`.
 `WX X N` reads only `X.K` and `X.band` (through `Dirty.P`, `EngineEnd.Tup`, `EngineEnd.aval`), so the other
 fields of `Dirty.Data` are left free: the values are stated for EVERY `X` with these bands, and the first
 conjunct says that such an `X` exists (a `Dirty.Data` carries a position set and a companion choice, and a
 closed statement cannot build one without a proof). For every such `X`: the primes of distinct bands are
 disjoint (the hypothesis of `CofPlan.FbTau`; `CofPlan.BandHyp` forces it: a band with `w_i ≤ 0` has no prime,
 and `w_i > 0` with `8 c w_i ≤ w_{i+1}` puts band `i` below band `i+1`); the products of the tuples are
 `10, 14, 15, 21`; there are `4` tuples; and `W_X(10) = 1`, `W_X(30) = 2`,
 `W_X(210) = 4`. Two boundary values: `W_X(0) = 4` (every integer divides `0`, so `W_X(0)` counts every tuple,
 while `(Nat.divisors 0).card = 0`) and `W_X(-30) = 2` (divisibility in `ℤ` does not see the sign).
* `Tau3Values` : `τ(n)^3` at `n = 1, 12, 360` is `1, 216, 13824`, in the form of `CofPlan.BandShiu`,
 `((n.divisors.card : ℝ)) ^ 3` (cast of the natural number to `ℝ`, natural exponent `3`); the form
 `((n.divisors.card : ℕ) : ℝ) ^ 3` of `CofTII.TailSum` elaborates to the same term.
-/

namespace NoShiuPins

/-- `NoShiu.Main` implies `Cof.Main`: deleting the hypothesis `Cof.ShiuTau3` weakens nothing. -/
def MainImp : Prop := NoShiu.Main → Cof.Main

/-- `CofPlan.WX` on the two-band family `{2, 3}`, `{5, 7}`: at `N = 10, 30, 210` it is `1, 2, 4`; at `N = 0` it
counts all `4` tuples; at `N = -30` it equals its value at `30`. The first conjunct makes the rest non-vacuous. -/
def WXValues : Prop :=
  (∃ X : Dirty.Data, X.K = 2 ∧
    ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then ({2, 3} : Finset ℕ) else {5, 7}) ∧
  ∀ X : Dirty.Data, X.K = 2 →
    (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then ({2, 3} : Finset ℕ) else {5, 7}) →
      (∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j)) ∧
      Finset.univ.image (fun a : EngineEnd.Tup X => EngineEnd.aval a) = {10, 14, 15, 21} ∧
      Fintype.card (EngineEnd.Tup X) = 4 ∧
      CofPlan.WX X 10 = 1 ∧ CofPlan.WX X 30 = 2 ∧ CofPlan.WX X 210 = 4 ∧
      CofPlan.WX X 0 = 4 ∧ CofPlan.WX X (-30) = 2

/-- `τ(1)^3 = 1`, `τ(12)^3 = 216`, `τ(360)^3 = 13824`, with `τ(n)^3` written as in `CofPlan.BandShiu`. -/
def Tau3Values : Prop :=
  (((1 : ℕ).divisors.card : ℝ)) ^ 3 = 1 ∧
    (((12 : ℕ).divisors.card : ℝ)) ^ 3 = 216 ∧
    (((360 : ℕ).divisors.card : ℝ)) ^ 3 = 13824

end NoShiuPins
