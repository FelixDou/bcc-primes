import Cof2Defs

/-!
# Frozen definitions for ThmCof (the paper, Theorems thm:cofactor, lines 178-187, and thm:low, lines
1160-1168; deduction at lines 243 and 1167)

Imports by name the frozen `Cof2Defs`, and through it `CofDefs` (`Cof.CofBody`, `Cof.MobType`), `TypeIDefs`
(`TypeI.av`), `RoughDefs`, `EngAsmDefs`. Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`.

* `Sh X ξ G ν x h` : the inner sum `S_h = ∑_{a ∈ A_T, x < ah - ν ≤ 2x} ξ(a) G(ah - ν)` of the theorem, over the
 tuples `a` of `X` (one prime from each band), `ξ` a function on the products.
* `Body1`, `Body2` : the two displays of Theorem thm:cofactor, `∑_h |S_h| ≪ x L^{-A}` with `G = g` of Möbius type
 and with `G = Λ - Λ_w`, for bands in the generality of the frozen `Cof.CofBody` and `Cof2.Cof2Body` (band
 `i` = the primes of `(e^{w_i}, e^{c w_i}]`, `8c w_i ≤ w_{i+1}`, `C_♭ log L ≤ w_i`, `c w_i ≤ L^ϑ`). The sum over
 `h` is over `1 ≤ h ≤ ⌊2x⌋ + |ν|`; `S_h = 0` for larger `h` (a pin).
* `StartBands X c θ x w1` : the bands of a `K`-subset `T` of the bands with start `w1` (lines 210-216):
 `w_i = w1 (8c)^{t_i}` with `t` strictly increasing (`t_i + 1` is the index of the band), `c w_i ≤ L^ϑ`.
* `Low1Body`, `Low2Body` : Theorem thm:low (lines 1162-1164): the two estimates for every start `w1` with
 `C_♭ log L ≤ w1 ≤ L^κ`, uniformly in `w1`, for every `C_♭ ≥ C_♭0`; `g` multiplicative with values in the unit
 disc and `g(p) = -1` for primes `p > Z` (`MultD` is the text of `Mob.MultD`).
* `Std1Body`, `Std2Body` : Theorem thm:cofactor as printed (lines 180-187): the standard start `w1 = L^κ`.
* `Main1 := Cof.CofBody → Body1`, `Main2 := Cof2.Cof2Body → Body2`, `MainLow := Body1 → Body2 → Low1Body ∧ Low2Body`,
 `MainStd := Low1Body → Low2Body → Std1Body ∧ Std2Body`.

NOT claimed: the printed theorems have ONE `K_0` (and one `C_♭`) for both displays. Here each display has its own,
because the frozen `Cof.CofBody` and `Cof2.Cof2Body` each assert the existence of one.
-/

namespace ThmCof

open Dirty EngineEnd Finset

open Classical in
/-- `S_h = ∑_{a ∈ A_T, x < ah - ν ≤ 2x} ξ(a) G(ah - ν)`. -/
noncomputable def Sh (X : Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) : ℂ :=
  ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i},
    if x < ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧ ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
      ξ (TypeI.av a) * G ((((TypeI.av a * h : ℕ) : ℤ) - ν).toNat)
    else 0

/-- The first display of Theorem thm:cofactor, in the generality of `Cof.CofBody`. -/
def Body1 : Prop :=
  ∀ (c κ θ A : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
      ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ g g0 : ℕ → ℂ),
            (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
              (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
            (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
            (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
            (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Cof.MobType x κ g g0 →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖Sh X (sig ξ) g ν x h‖ ≤ C * x * Real.log x ^ (-A)

/-- The second display of Theorem thm:cofactor, in the generality of `Cof2.Cof2Body`. -/
def Body2 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
        ∀ ν : ℤ, ν ≠ 0 →
          ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
              (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
              (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
              (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
              (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
              Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                  ‖Sh X (sig ξ) (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
                C * x * Real.log x ^ (-A)

/-- The bands of a `K`-subset of the bands with start `w1` (lines 210-216): `w_i = w1 (8c)^{t_i}` with `t` strictly
increasing, and `c w_i ≤ L^ϑ`. The standard start is `w1 = L^κ`. -/
def StartBands (X : Data) (c θ x w1 : ℝ) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∃ t : Fin X.K → ℕ, StrictMono t ∧ ∀ i : Fin X.K, X.w i = w1 * (8 * c) ^ (t i)) ∧
  (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- Multiplicative with values in the unit disc (the text of `Mob.MultD`). -/
def MultD (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n : ℕ, ‖f n‖ ≤ 1

/-- Theorem thm:low, first estimate (lines 1162-1164): every start `C_♭ log L ≤ w1 ≤ L^κ`, every `C_♭ ≥ C_♭0`. -/
def Low1Body : Prop :=
  ∀ (c κ θ A : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 → 0 < A →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (w1 : ℝ) (X : Data) (_ : X.K = K0) (ξ g : ℕ → ℂ),
          Cflat * Real.log (Real.log x) ≤ w1 → w1 ≤ Real.log x ^ κ →
          StartBands X c θ x w1 → (∀ p : ℕ, ‖ξ p‖ ≤ 1) → MultD g →
          (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
          ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖Sh X (sig ξ) g ν x h‖ ≤ C * x * Real.log x ^ (-A)

/-- Theorem thm:low, second estimate. `B` depends on `A` only. -/
def Low2Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (w1 : ℝ) (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
            Cflat * Real.log (Real.log x) ≤ w1 → w1 ≤ Real.log x ^ κ →
            StartBands X c θ x w1 → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
            Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Sh X (sig ξ) (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)

/-- Theorem thm:cofactor as printed, first display (lines 181-183): the standard start `w1 = L^κ`. -/
def Std1Body : Prop :=
  ∀ (c κ θ A : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 → 0 < A →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ g : ℕ → ℂ),
          StartBands X c θ x (Real.log x ^ κ) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) → MultD g →
          (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
          ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), ‖Sh X (sig ξ) g ν x h‖ ≤ C * x * Real.log x ^ (-A)

/-- Theorem thm:cofactor as printed, second display (lines 181, 184). `B` depends on `A` only. -/
def Std2Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ : ℕ → ℂ) (w : ℝ),
            StartBands X c θ x (Real.log x ^ κ) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
            Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Sh X (sig ξ) (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)

/-- The first display from the first bound of (eq:cofactorg). -/
def Main1 : Prop := Cof.CofBody → Body1

/-- The second display from the second bound of (eq:cofactorg). -/
def Main2 : Prop := Cof2.Cof2Body → Body2

/-- Theorem thm:low (every start), each estimate with its own `K_0`. -/
def MainLow : Prop := Body1 → Body2 → Low1Body ∧ Low2Body

/-- Theorem thm:cofactor as printed (the standard start), each display with its own `K_0`. -/
def MainStd : Prop := Low1Body → Low2Body → Std1Body ∧ Std2Body

end ThmCof
