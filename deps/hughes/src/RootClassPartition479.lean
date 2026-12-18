import RootDecompDefs479
import RootcountDefs

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ClassPartition; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ClassPartition : Prop :=
  ∀ (A B : ℝ) (ν : ℤ) (Sp : Finset ℕ) (lam : (p : ℕ) → Option (ZMod p))
    (I1 I2 I3 : Set ℝ),
    0 < A → 0 < B → (∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) →
    I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 2 → I3 ⊆ Set.Ico 0 1 →
    ∃ hc : (classes Sp ν lam).Finite,
      lineCount A B ν Sp lam I1 I2 I3 =
        ∑ g0 ∈ hc.toFinset, Nat.card (RootSet A B (modulus Sp) g0 I1 I2 I3)

end RootDecomp479
