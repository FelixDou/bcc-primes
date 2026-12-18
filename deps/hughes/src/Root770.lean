import ArcL2Plan

/-! Root composite check for n10.
Hypotheses in the order n9, n18, n19, n20, n22, n23, n24. -/

namespace Audit770Root

theorem arcL2_of_parts (h9 : ArcsAL.MvMaj) (h18 : ArcsALPlan.AdmBounds) (h19 : ArcsALPlan.MalPoint)
    (h20 : ArcsALPlan.SmallPart) (h22 : ArcsALPlan.SparsePart) (h23 : ArcsALPlan.BandSplit)
    (h24 : ArcsALPlan.ArcL2FromParts) : ArcsAL.ArcL2 :=
  fun hZ hS2 hMel hMV => h24 h18 (h20 (h9 hMV)) (h22 hS2 (h19 hMel)) h23 hZ

end Audit770Root
