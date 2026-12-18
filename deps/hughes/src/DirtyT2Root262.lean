import DirtyT2

/-!
The T2 root `Dirty.T2` (node n7, DirtyT2.lean) from its five frozen pieces, taken as hypotheses in this
order: `Schur` (n8), `SummandsF` (n9), `SummandsBk` (n10), `DetS` (n11), `DetT` (n12). Nothing else is
assumed and none of them is reproved here.
-/

namespace Dirty

theorem t2_of (hSchur : Schur) (hSF : SummandsF) (hSBk : SummandsBk) (hDS : DetS) (hDT : DetT) :
    T2 :=
  ⟨hSchur, hSF, hSBk, hDS, hDT⟩

end Dirty
