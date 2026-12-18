import Cof2Plan

/-! Statement-only supplement to n99. Each conjunct is closed, uses the
original Cof2Plan definitions, and has no hypothesis or existential fixture.
S1-S5 address review mutations M1-M3. S6-S7 also distinguish the wrong
muE prime bound when the mutation is confined to W1 or to W2. -/

namespace Cof2PlanWeightPins1081

open Cof2Plan

def PlanWeightPins : Prop :=
  -- S1
  (W1a ((3 : ℝ) ^ (100 : ℕ)) 1 1 1 3 = (-1 : ℝ)) ∧
  -- S2
  (W2 ((3 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = -Real.log 5) ∧
  -- S3
  (W2 ((2 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = (0 : ℝ)) ∧
  -- S4
  (W1 ((3 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = -Real.log 5) ∧
  -- S5
  (W1 ((2 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = (0 : ℝ)) ∧
  -- S6
  (W1 ((5 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 25 = (0 : ℝ)) ∧
  -- S7
  (W2 ((5 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 25 = (0 : ℝ))

end Cof2PlanWeightPins1081
