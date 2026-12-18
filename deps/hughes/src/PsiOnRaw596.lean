import EndBijRemaining577

/-! Proof of `EngineEndPlan.PsiOnRaw` (paper lines 889-894), node n84. proof module, unit.
`η(a/Y) η(b/Y) ≠ 0` puts `a/Y, b/Y` in `[1,4]`, so the argument `-(ν(a-b)/Y)/ν = -(a/Y - b/Y)`
has absolute value at most `3 ≤ 4`, where `ψ₁ = 1`. -/

namespace Fable596Psi
open Dirty EngineEndPlan

theorem psiOnRaw : EngineEndPlan.PsiOnRaw := by
  intro k ν a b hν hY hη hψ hab
  have ha : k.η ((a : ℝ) / k.Y) ≠ 0 := left_ne_zero_of_mul hab
  have hb : k.η ((b : ℝ) / k.Y) ≠ 0 := right_ne_zero_of_mul hab
  obtain ⟨ha1, ha4⟩ := hη _ ha
  obtain ⟨hb1, hb4⟩ := hη _ hb
  apply hψ
  have hν' : (ν : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hν
  have hY' : k.Y ≠ 0 := ne_of_gt hY
  have key : -((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ)) =
      -((a : ℝ) / k.Y - (b : ℝ) / k.Y) := by
    push_cast
    field_simp
  rw [key, abs_neg, abs_le]
  constructor <;> linarith

end Fable596Psi
