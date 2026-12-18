import Mathlib
namespace Dirty.P268
open scoped BigOperators
noncomputable section

theorem fiber_sum_le {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (key : A → C) (f : A → ℝ) (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hf : ∀ a, f a ≤ w (key a))
    (hc : ∀ c, Fintype.card {a : A // key a = c} ≤ 16) :
    ∑ a, f a ≤ 16 * ∑ c, w c := by
  calc ∑ a, f a ≤ ∑ a, w (key a) := Finset.sum_le_sum (fun a _ => hf a)
    _ = ∑ c, ∑ a : {a : A // key a = c}, w (key a.1) :=
      (Fintype.sum_fiberwise key (fun a => w (key a))).symm
    _ = ∑ c, (Fintype.card {a : A // key a = c} : ℝ) * w c := by
      apply Finset.sum_congr rfl
      intro c _
      have he : (∑ a : {a : A // key a = c}, w (key a.1)) =
          ∑ _a : {a : A // key a = c}, w c := by
        apply Finset.sum_congr rfl
        intro a _
        rw [a.2]
      rw [he]
      simp
    _ ≤ ∑ c, 16 * w c := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_right _ (hw c)
      exact_mod_cast hc c
    _ = 16 * ∑ c, w c := (Finset.mul_sum _ _ _).symm
end
end Dirty.P268
