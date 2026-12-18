import ThmCofDefs

/-!
# Plan statements for ThmCof (the paper lines 178-187, 210-216, 243, 1160-1168)

Imports by name the frozen `ThmCofDefs` (and through it `Cof2Defs`, `CofDefs`, `TypeIDefs`, `DirtyDefs`).
Statements only: no proofs and no new definitions. `L = log x`, `Z = exp(L^{1-κ})`.

* `RegroupOne` : the regrouping for one value `d ≥ 1` of `av a` (the substitution `n = d h - ν`), `fa = 1`.
* `Regroup` : the goal's step (1), in the form the deductions of `ThmCof.Main1` and `ThmCof.Main2` use: for
 `x ≥ |ν| + 1`, `∑_{⌊x⌋ < n ≤ ⌊2x⌋} G(n) 𝔉((1:ℕ) n + ν) = ∑_{1 ≤ h ≤ ⌊2x⌋ + |ν|} γ(h) S_h`.
* `UnitGamma` : step (2): `γ(h) = conj(S_h)/|S_h|` (`0` when `S_h = 0`) has `|γ(h)| ≤ 1` and `γ(h) S_h = |S_h|`.
* `StartToBands` : step (3): the bands of `StartBands X c θ x w1` with `w1 ≥ 0` and `w1 ≥ C_♭ log L` satisfy the
 four band hypotheses of `Cof.CofBody` and `Cof2.Cof2Body`, in their frozen text (`8c ≥ 1`).
* `MultMobType` : step (3): `g` with `ThmCof.MultD` and `g(p) = -1` for every prime `p > Z` has
 `Cof.MobType x κ g g`. (It is used in the deduction of `ThmCof.MainLow`: `Low1Body` assumes `MultD`,
 `Body1` assumes `MobType`.)
* `StdStart` : the standard start is admissible for large `x`: `C_♭ log L ≤ L^κ` (used in `ThmCof.MainStd`).
* `BandNonempty` : a band with `w ≥ log 2` and `c ≥ 2` holds a prime (Bertrand); an optional input of `Live`.
* `Live` : non-vacuity: for `c ≥ 2`, `κ < θ`, every `K0` and all large `x`, every start `log 2 ≤ w1 ≤ L^κ` has
 bands `X` with `X.K = K0` and `StartBands X c θ x w1`, every band nonempty. (This implies the goal's form,
 which adds `0 < θ < 1/2`, `0 < κ`, `κ < (1 - 2θ)/3` and `K0 ≥ 1`.)
-/

namespace ThmCofPlan

open Dirty EngineEnd Finset

/-- The regrouping for one multiplier `d = av a ≥ 1`, `fa = 1`, `x ≥ |ν| + 1`. -/
def RegroupOne : Prop :=
  ∀ (d : ℕ) (G γ : ℕ → ℂ) (ν : ℤ) (x : ℝ), 1 ≤ d → |(ν : ℝ)| + 1 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (if d ∣ (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat then
          G n * γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d) else 0) =
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        (if x < ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧ ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
          γ h * G ((((d * h : ℕ) : ℤ) - ν).toNat) else 0)

/-- The goal's step (1), `fa = 1`, in the form used: the sum over `n` of `G(n) 𝔉(n + ν)` is the sum over the
cofactor `1 ≤ h ≤ ⌊2x⌋ + |ν|` of `γ(h) S_h`, for `x ≥ |ν| + 1`, every `X`, `ξ`, `G`, `γ`. -/
def Regroup : Prop :=
  ∀ (X : Data) (ξ G γ : ℕ → ℂ) (ν : ℤ) (x : ℝ), |(ν : ℝ)| + 1 ≤ x →
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, G n * TypeI.Fb X ξ γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat) =
      ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), γ h * ThmCof.Sh X ξ G ν x h

open Classical in
/-- Step (2): `γ(h) = conj(S_h)/|S_h|`, `0` when `S_h = 0`, has values in the unit disc and `γ(h) S_h = |S_h|`. -/
def UnitGamma : Prop :=
  ∀ (X : Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ),
    ‖(if ThmCof.Sh X ξ G ν x h = 0 then 0 else
        (starRingEnd ℂ) (ThmCof.Sh X ξ G ν x h) / ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ))‖ ≤ 1 ∧
    (if ThmCof.Sh X ξ G ν x h = 0 then 0 else
        (starRingEnd ℂ) (ThmCof.Sh X ξ G ν x h) / ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ)) *
      ThmCof.Sh X ξ G ν x h = ((‖ThmCof.Sh X ξ G ν x h‖ : ℝ) : ℂ)

/-- Step (3): a start `w1 ≥ 0`, `w1 ≥ C_♭ log L` gives the four band hypotheses of `Cof.CofBody` and
`Cof2.Cof2Body`, in their frozen text. -/
def StartToBands : Prop :=
  ∀ (X : Data) (c θ x w1 Cflat : ℝ), 1 ≤ 8 * c → 0 ≤ w1 → Cflat * Real.log (Real.log x) ≤ w1 →
    ThmCof.StartBands X c θ x w1 →
      (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
      (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
      (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
      (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- Step (3), second part: multiplicative `g` in the unit disc with `g(p) = -1` for primes `p > Z` is of Möbius
type with `g0 = g`. -/
def MultMobType : Prop :=
  ∀ (x κ : ℝ) (g : ℕ → ℂ), ThmCof.MultD g →
    (∀ p : ℕ, p.Prime → Real.exp (Real.log x ^ (1 - κ)) < (p : ℝ) → g p = -1) →
      Cof.MobType x κ g g

/-- The standard start `w1 = L^κ` is admissible for large `x`: `C_♭ log L ≤ L^κ`. -/
def StdStart : Prop :=
  ∀ κ Cflat : ℝ, 0 < κ → ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → Cflat * Real.log (Real.log x) ≤ Real.log x ^ κ

/-- A band `{p prime : e^w < p ≤ e^{cw}}`, in the frozen text of the band hypothesis, is nonempty for
`c ≥ 2` and `w ≥ log 2` (Bertrand's postulate: `e^w < p ≤ 2 e^w ≤ e^{cw}`). -/
def BandNonempty : Prop :=
  ∀ c w : ℝ, 2 ≤ c → Real.log 2 ≤ w →
    ((Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))).Nonempty

/-- Non-vacuity: for `c ≥ 2`, `κ < θ`, every `K0` and all large `x`, every start `log 2 ≤ w1 ≤ L^κ` has bands
`X` with `X.K = K0` and `StartBands X c θ x w1`, every band nonempty. -/
def Live : Prop :=
  ∀ (c κ θ : ℝ) (K0 : ℕ), 2 ≤ c → κ < θ →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ w1 : ℝ, Real.log 2 ≤ w1 → w1 ≤ Real.log x ^ κ →
      ∃ X : Data, X.K = K0 ∧ ThmCof.StartBands X c θ x w1 ∧
        ∀ i : Fin X.K, (X.band i).Nonempty ∧ (P X i).Nonempty

end ThmCofPlan
