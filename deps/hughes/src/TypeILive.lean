import TypeIDefs

/-!
# Non-vacuity for TypeI (the paper sec:typeI, lines 511-549; the bands of sec:amp, lines 210-216)

Imports the frozen `TypeIDefs` by name. Fresh namespace `TypeILive`. Statements only; no proofs.

* `LiveInst` : for all `K0 ≥ 1`, `k ≥ 1`, `θ ∈ (0,1)`, `cA > 0`, `v1 > 0`, `F > 1`, `ν ≠ 0` and all large `x`
 there is `X` with `X.K = K0`, `Bands X x θ F`, every band nonempty, `V_i ≤ v1` and no band prime dividing
 `ν`, together with data meeting every other hypothesis of each target for which the left side of that
 target is not zero: the sum of (eq:ap) at some modulus `y ≥ 2` is positive (ApBody); the left side of
 lem:ls is positive for some `R ≥ 1` (LsBody); `TLeft ≠ TMain` for some `W` with the support and size
 conditions of lem:typeI and some `R0` with `1 ≤ R0 ≤ F^{1/10}` (TypeIBody).
* `PaperBands` : the paper's bands, in the exact form of the band hypotheses of the frozen thm:engine
 (`EngineAsm.EngineBody`, Engine): band `i` is the set of primes of `(e^{w_i}, e^{c w_i}]`,
 `w_j ≥ 8 c w_i` for consecutive `i, j`, `C♭ log L ≤ w_i`, `c w_i ≤ L^θ`, `L = log x`.
* `LivePaper` : for `c ≥ 2`, `C♭ ≥ 0` and `x ≥ e`, the paper's bands satisfy `Bands X x θ (L^{C♭})`, and
 every band is nonempty when every `w_i ≥ 1`.
* `Live := LiveInst ∧ LivePaper`.
-/

namespace TypeILive

open Dirty TypeI Finset

/-- Instances: every hypothesis of each target holds, with a nonzero left side. -/
def LiveInst : Prop :=
  ∀ (K0 k : ℕ) (θ cA v1 F : ℝ) (ν : ℤ), 1 ≤ K0 → 1 ≤ k → 0 < θ → θ < 1 → 0 < cA → 0 < v1 →
    1 < F → ν ≠ 0 →
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∃ X : Data, X.K = K0 ∧ TypeI.Bands X x θ F ∧ (∀ i : Fin X.K, (P X i).Nonempty) ∧
        (∀ i : Fin X.K, Vb X i ≤ v1) ∧ (∀ i : Fin X.K, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) ∧
        (∃ (ξ γ : ℕ → ℂ) (y : ℕ), (∀ n, ‖ξ n‖ ≤ 1) ∧ (∀ n, ‖γ n‖ ≤ 1) ∧ 2 ≤ y ∧
          (y : ℝ) ≤ x ^ (9 / 20 : ℝ) ∧
          0 < ∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]),
            ‖TypeI.Fb X ξ γ N‖) ∧
        (∃ (R : ℝ) (ξ γ : ℕ → ℂ) (lo hi : ℕ), 1 ≤ R ∧ (∀ n, ‖ξ n‖ ≤ 1) ∧ (∀ n, ‖γ n‖ ≤ 1) ∧
          1 ≤ lo ∧ (hi : ℝ) ≤ cA * x ∧
          0 < ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (1 / ((j + 1).totient : ℝ)) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
                (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
              ‖∑ N ∈ Icc lo hi, TypeI.Fb X ξ γ N * χ (N : ZMod (j + 1))‖) ∧
        (∃ (R0 : ℝ) (ξ γ W : ℕ → ℂ) (lo hi : ℕ), 1 ≤ R0 ∧ R0 ≤ F ^ (1 / 10 : ℝ) ∧
          (∀ n, ‖ξ n‖ ≤ 1) ∧ (∀ n, ‖γ n‖ ≤ 1) ∧ 1 ≤ lo ∧ (hi : ℝ) ≤ cA * x ∧
          (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs) ∧
          (∀ y : ℕ, ‖W y‖ ≤ (TypeI.tau k y : ℝ) * Real.log x ^ (k : ℝ)) ∧
          TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi ≠
            TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ W ν ξ γ lo hi R0)

/-- The paper's bands, as in the band hypotheses of the frozen `EngineAsm.EngineBody`. -/
def PaperBands (X : Data) (c θ Cflat x : ℝ) : Prop :=
  (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
  (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
  (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
  (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ)

/-- The paper's bands satisfy `Bands` with `f = L^{C♭}`, and are nonempty when every `w_i ≥ 1`. -/
def LivePaper : Prop :=
  ∀ (c θ Cflat x : ℝ) (X : Data), 2 ≤ c → 0 ≤ Cflat → Real.exp 1 ≤ x → PaperBands X c θ Cflat x →
    TypeI.Bands X x θ (Real.log x ^ Cflat) ∧
      ((∀ i : Fin X.K, 1 ≤ X.w i) → ∀ i : Fin X.K, (P X i).Nonempty)

/-- Non-vacuity. -/
def Live : Prop := LiveInst ∧ LivePaper

end TypeILive
