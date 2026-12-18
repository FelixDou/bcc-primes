import Cof2Plan

/-!
# Cof2PlanB: correction of `Cof2Plan.ModelTypeI` and the root over it (Cofactor2)

Imports the frozen `Cof2Plan` by name. Only closed `Prop`s; no proofs. No definition of `Cof2Plan` is restated.

`Cof2Plan.ModelTypeI` (frozen in `Cof2Plan.lean`) is FALSE: its conjunct (ii) omits `1 ≤ 𝔞` and `ν ≠ 0`, and at
`𝔞 = 1`, `ν = 0` one has `M0 1 0 = 0`, `¬ Nat.Coprime 2 0`, `0 ≤ 1`, while `Cof2.Lw 1 2 = 1` (kernel-checked).
* `ModelTypeI` : the same three conjuncts with `1 ≤ 𝔞 → ν ≠ 0 →` added in (ii) (then `M0 ≥ 2` and every prime of
 `gcd(n, M0)` is `≤ M0 ≤ w`). Conjuncts (i) and (iii) are verbatim those of `Cof2Plan.ModelTypeI`.
* `Root` : `Cof2Plan.Root` with `Cof2PlanB.ModelTypeI` in place of `Cof2Plan.ModelTypeI` (the root uses only (iii)).
-/

namespace Cof2PlanB

open Dirty EngineEnd Finset

open Classical in
/-- Step (1), corrected: (i) `Lw w n = c(w) ∑_{e ∣ n, e ∣ P_𝔯(w)} μ(e)` for `(n, 2𝔞ν) = 1`; (ii) `Lw w n = 0`
for `𝔞 ≥ 1`, `ν ≠ 0`, `n ≥ 1`, `(n, 2𝔞ν) > 1`, `w ≥ 2𝔞|ν|`; (iii) the truncation at `e ≤ E`. -/
def ModelTypeI : Prop :=
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), Nat.Coprime n (Cof2Plan.M0 fa ν) →
    Cof2.Lw w n = Rough.cZ w * ∑ e ∈ n.divisors, (if Cof2Plan.Pfr fa ν w e then Cof2Plan.mu e else 0)) ∧
  (∀ (fa : ℕ) (ν : ℤ) (w : ℝ) (n : ℕ), 1 ≤ fa → ν ≠ 0 → 1 ≤ n → ¬ Nat.Coprime n (Cof2Plan.M0 fa ν) → ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ w →
    Cof2.Lw w n = 0) ∧
  (∀ (c κ θ A : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), Cof2Plan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
          ‖Cof2Plan.Sn X ξ γ fa ν x (Cof2.Lw w) - Cof2Plan.TI X ξ γ fa ν x (fun _ => 1) (Cof2Plan.Wmod x fa ν w)‖ ≤
            C * x * Real.log x ^ (-A))

/-- The decomposition of the target over the corrected `ModelTypeI` (`ShiuTau3` unused). -/
def Root : Prop :=
  Cof2Plan.Vaughan → Cof2Plan.PrimePower → ModelTypeI → Cof2Plan.T12Trunc → Cof2Plan.T3Engine →
    Cof2Plan.T12TypeI → Cof2Plan.VrMain → Cof2.Main

end Cof2PlanB
