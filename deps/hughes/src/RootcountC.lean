import RootcountDefs
namespace Rootcount
def C : Prop := ∃ C0 : ℝ, ∀ A B : ℝ, 2 ≤ A → 2 ≤ B →
  ∀ S : ℕ, Squarefree S → ∀ g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
  ∀ a1 b1 a2 b2 a3 b3 : ℝ,
    1 ≤ a1 → a1 ≤ b1 → b1 ≤ 16 → 1 ≤ a2 → a2 ≤ b2 → b2 ≤ 16 →
    0 ≤ a3 → a3 ≤ b3 → b3 ≤ 1 → ∀ I1 I2 I3 : Set ℝ,
    Set.Ioo a1 b1 ⊆ I1 → I1 ⊆ Set.Icc a1 b1 →
    Set.Ioo a2 b2 ⊆ I2 → I2 ⊆ Set.Icc a2 b2 →
    Set.Ioo a3 b3 ⊆ I3 → I3 ⊆ Set.Icc a3 b3 → I3 ⊆ Set.Ico 0 1 →
    (RootSet A B S g0 I1 I2 I3).Finite ∧
    |(Nat.card (RootSet A B S g0 I1 I2 I3) : ℝ) -
      A * B * (b1-a1) * (b2-a2) * (b3-a3) /
        (Real.pi ^ 2 / 6 * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ))| ≤
      C0 * A * B * (S : ℝ)^2 * (min A B) ^ (-(1/100 : ℝ))
/-- Non-vacuity does not assume C: the main term dominates each fixed proposed error constant. -/
def CNonvacuous : Prop :=
  RootSet 2 2 1 1 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} ∧
  (∀ C0 : ℝ, ∃ X : ℝ, 2 ≤ X ∧ ∀ A : ℝ, X ≤ A →
    C0 * A * A * (1 : ℝ)^2 * (min A A) ^ (-(1/100 : ℝ)) <
    A * A * (16-1) * (16-1) * (1-0) /
      (Real.pi ^ 2 / 6 * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 1)) : ℝ))) ∧
  (C → ∃ X : ℝ, 2 ≤ X ∧ ∀ A : ℝ, X ≤ A →
    (RootSet A A 1 1 (Set.Icc 1 16) (Set.Icc 1 16) (Set.Ico 0 1)).Nonempty)
end Rootcount
