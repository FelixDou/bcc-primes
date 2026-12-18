import Cof2Defs

/-! Statement only. Non-vacuity for every fixed parameter choice admitted by
Cof2.Cof2Body. No standard-start condition is added: that construction needs
kappa < theta, which is absent from the target. No proof is included. -/
namespace Cof2Live1063

def Nonvacuity : Prop :=
  ∀ (B c κ θ : ℝ) (K0 : ℕ) (Cflat : ℝ),
    2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ K0 →
      ∃ x0 : ℝ, 1 < x0 ∧ ∀ x : ℝ, x0 ≤ x →
        ∃ (w : ℝ) (X : Dirty.Data),
          Real.log x ^ B ≤ w ∧ w ≤ Real.exp (Real.log x ^ (1 - κ)) ∧
          X.K = K0 ∧
          (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
          (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
          (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
          (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
          (∀ i : Fin X.K, (X.band i).Nonempty)

end Cof2Live1063
