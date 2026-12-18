import ArcL2Plan

/-!
# unit: target root n9 `ArcsAL.MvMaj` (the paper lines 1062-1066)

`MvMaj := MV → MvMajBody`, from the frozen statements of
n15 `ArcsALPlan.CoefBound`, n16 `ArcsALPlan.Tau2` and n17 `ArcsALPlan.MvMajFromCoef`,
taken as hypotheses in that order. MV stays the target's own hypothesis.
-/

namespace MvMajRoot772

/-- **n9** `ArcsAL.MvMaj` from n15 (CoefBound), n16 (Tau2), n17 (MvMajFromCoef). -/
theorem root (h15 : ArcsALPlan.CoefBound) (h16 : ArcsALPlan.Tau2)
    (h17 : ArcsALPlan.MvMajFromCoef) : ArcsAL.MvMaj :=
  fun hMV => h17 h15 h16 hMV

end MvMajRoot772
