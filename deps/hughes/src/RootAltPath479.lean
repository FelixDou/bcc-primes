import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen AltPath; source/hypothesis/edge map and proof price: REPORT479.md. -/
def AltPath : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (R : ℕ) (x y : ι),
    ((M * Mᴴ) ^ R) x y =
      ∑ f ∈ (Finset.univ : Finset (Fin (2 * R + 1) → ι)).filter
          (fun f => f 0 = x ∧ f (Fin.last (2 * R)) = y),
        ∏ j : Fin (2 * R),
          if (j : ℕ) % 2 = 0 then M (f j.castSucc) (f j.succ) else star (M (f j.succ) (f j.castSucc))

end RootDecomp479
