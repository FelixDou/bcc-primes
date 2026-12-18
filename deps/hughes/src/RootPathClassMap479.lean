import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen PathClassMap; source/hypothesis/edge map and proof price: REPORT479.md. -/
def PathClassMap : Prop :=
  (∀ (X : Data) (ν : ℤ) (R : ℕ) (p : PathV X R),
    Function.Injective (val (X := X)) → Coherent X R p →
    ∀ Q : Vec, LineCond X ν R p Q ↔
      ∀ q ∈ primesOf X R p, ellP q ν Q.1 (cOf Q) = lambdaOf X R p q) ∧
  (∀ (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R),
    ¬ Coherent X R p → Ncount X k ν A B R p = 0)

end RootDecomp479
