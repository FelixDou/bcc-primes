import EngineH

/-!
Optional independently provable components of Engine.H.
They import the frozen statement rather than duplicating its definitions.
The complex order below is Mathlib's order on real complex numbers.
-/

namespace Engine

open Matrix
open scoped ComplexOrder

/-- The spectral/Jensen component, for every positive semidefinite matrix.
This is proposed as a proof input for H(a), not as an extra hypothesis in H.
-/
def HMoment : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (R : ℕ),
    M.PosSemidef → 1 ≤ R →
    (star f ⬝ᵥ (M *ᵥ f)).re ≤
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) *
        (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) ∧
    0 ≤ Reg.normSq f ∧
    0 ≤ (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ∧
    (Reg.normSq f = 0 →
      (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re = 0 ∧
      Reg.normSq f ^ (1 - 1 / (R : ℝ)) = (if R = 1 then 1 else 0) ∧
      Reg.normSq f ^ ((1 - 1 / (R : ℝ)) / 2) = (if R = 1 then 1 else 0)) ∧
    ((star f ⬝ᵥ ((M ^ R) *ᵥ f)).re = 0 →
      (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (R : ℝ)) = 0 ∧
      (star f ⬝ᵥ ((M ^ R) *ᵥ f)).re ^ (1 / (2 * (R : ℝ))) = 0)

/-- The supported-vector trace bound for an arbitrary PSD matrix.
There is no power or nonempty-support hypothesis. H(c) uses M=B^R.
-/
def HTrace : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (f : ι → ℂ) (S : Finset ι),
    M.PosSemidef → (∀ i : ι, i ∉ S → f i = 0) →
    (star f ⬝ᵥ (M *ᵥ f)).re ≤
      (∑ i ∈ S, (M i i).re) * ∑ i ∈ S, ‖f i‖ ^ 2

end Engine
