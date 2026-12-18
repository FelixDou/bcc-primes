import EngAsmDefs

/-!
# Working statement shape for the non-vacuity EngLive of Engine (the paper lines 829-835)

Local feasibility file. Not frozen, not filed. Imports `EngAsmDefs` by name and restates no
definition. Only a statement; no proof.

`EngLive`: for every `K0 ≥ 1`, `c ≥ 2`, `κ, θ > 0` with `2θ + 3κ < 1`, `C ≥ 0`, `cX > 0`, `C_♭ ≥ 1` there is
`x1` such that for every `x ≥ x1` there are `X : Data` with `X.K = K0`, `M`, `N`, `γ`, `ξ`, `α`, `β`
satisfying the data hypotheses of `EngineAsm.EngineBody`, copied as text and in the same order, and
moreover `α ≠ 0`, `β ≠ 0` and every band `P_i` has a prime (so `Tup X` is nonempty).
-/

namespace EngLiveS

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex

/-- Non-vacuity of `EngineAsm.EngineBody` at general `K0` (lines 829-835). The conjuncts before the last
three are the data hypotheses of `EngineBody`, verbatim and in its order. -/
def EngLive : Prop :=
  ∀ (K0 : ℕ), 1 ≤ K0 → ∀ (c κ θ C cX Cflat : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
    0 ≤ C → 0 < cX → 1 ≤ Cflat →
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
        x ^ (1 / 6 : ℝ) ≤ M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧ M * N ≤ cX * x ∧
        (∀ h : ℤ, ‖γ h‖ ≤ 1) ∧ (∀ p : ℕ, ‖ξ p‖ ≤ 1) ∧
        Adm x κ M α ∧
        (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) ∧
        (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) ∧
        (∃ m : ℤ, α m ≠ 0) ∧ (∃ s : ℤ, β s ≠ 0) ∧
        (∀ i : Fin X.K, (Dirty.P X i).Nonempty)

end EngLiveS
