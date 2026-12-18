import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ClassAlgebra; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ClassAlgebra : Prop :=
  ∀ (ν : ℤ) (Sp : Finset ℕ) (lam : (p : ℕ) → Option (ZMod p)),
    (∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
    Squarefree (modulus Sp) ∧ (classes Sp ν lam).Finite ∧
    Nat.card (classes Sp ν lam) = ∏ p ∈ Sp, p * (p - 1) ∧
    (Nat.card (classes Sp ν lam) : ℝ) /
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) =
      ∏ p ∈ Sp, ((p : ℝ) + 1)⁻¹

end RootDecomp479
