import PairPlanDefs

/-!
# Hol (the paper line 1023): Hölder over the intervals with the exponents 2, 2R/(R-1), 2R

Imports the frozen `PairPlanDefs` by name (for the namespace only). Statement only; no proof.

Written for the weights `a_j = ‖h_j‖^2`, `b_j = ‖f_j‖^2`, `c_j = ⟨f_j, 𝔅^R f_j⟩`:
`∑ a_j^(1/2) b_j^((R-1)/(2R)) c_j^(1/(2R)) ≤ (∑ a_j)^(1/2) (∑ b_j)^((R-1)/(2R)) (∑ c_j)^(1/(2R))`.
At `R = 1` the middle exponent is `0` and `x^0 = 1` also at `x = 0` (Lean's `0^0 = 1`), and the statement is
Cauchy-Schwarz; it is required for every `R ≥ 1`.
-/

namespace EnginePairPlan

/-- Hol: three-term Hölder in weight form, for every finite index set and every `R ≥ 1`. -/
def Hol : Prop :=
  ∀ (s : Finset ℤ) (a b c : ℤ → ℝ) (R : ℕ), 1 ≤ R →
    (∀ j ∈ s, 0 ≤ a j) → (∀ j ∈ s, 0 ≤ b j) → (∀ j ∈ s, 0 ≤ c j) →
    ∑ j ∈ s, a j ^ (1 / 2 : ℝ) * b j ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) * c j ^ (1 / (2 * (R : ℝ))) ≤
      (∑ j ∈ s, a j) ^ (1 / 2 : ℝ) * (∑ j ∈ s, b j) ^ (((R : ℝ) - 1) / (2 * (R : ℝ))) *
        (∑ j ∈ s, c j) ^ (1 / (2 * (R : ℝ)))

end EnginePairPlan
