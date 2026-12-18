import RootcountDefs
namespace Rootcount
def Na : Prop :=
  (∀ (u S : ℕ), 1 ≤ u → Squarefree S → ∀ u0 c0 v0 d0 : ℤ,
    Int.ModEq S (u : ℤ) u0 → Int.ModEq S (u0*d0-c0*v0) 1 →
    (Ru u S c0 v0 d0).Finite ∧
      (Nat.card (Ru u S c0 v0 d0) : ℝ) = (u : ℝ) * primeWeight u S) ∧
  (∀ (u S : ℕ), 1 ≤ u → Squarefree S → ∀ c0 v0 d0 c v : ℤ,
    (Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧
      Int.ModEq (u*S) (c*v) ((u : ℤ)*d0-1)) ↔
    ((u : ℤ)*((1+c*v)/(u : ℤ))-c*v=1 ∧
      Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧ Int.ModEq S ((1+c*v)/(u : ℤ)) d0))
def Nb : Prop := ∃ C : ℝ, ∀ A : ℝ, 2 ≤ A →
  ∀ S : ℕ, Squarefree S → ∀ (u0 : ZMod S) (a b : ℝ),
    1 ≤ a → a ≤ b → b ≤ 16 → ∀ I : Set ℝ,
    Set.Ioo a b ⊆ I → I ⊆ Set.Icc a b →
    |progressionSum A S u0 I -
      A * (b-a) / ((S : ℝ) * (Real.pi ^ 2 / 6)) * (slFactor S)⁻¹| ≤
      C * Real.log (2*A)
def SLCard : Prop := ∀ S : ℕ, Squarefree S →
  (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) =
    (S : ℝ)^3 * slFactor S
def NNonvacuous : Prop :=
  Ru 2 1 0 0 0 = {(1,1)} ∧ (Nat.card (Ru 2 1 0 0 0) : ℝ) = 2 * primeWeight 2 1 ∧
  Ru 2 2 1 1 1 = {(1,1),(3,3)} ∧ (Nat.card (Ru 2 2 1 1 1) : ℝ) = 2 * primeWeight 2 2 ∧
  progressionSum 2 1 0 (Set.Icc 1 1) = 1/2 ∧
  slFactor 1 = 1 ∧ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 1)) = 1
end Rootcount
