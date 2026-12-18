import ZsPlan

/-!
# unit: `ArcsZSPlan.Plan` (node n29) from its nine frozen components

The theorem assumes exactly the nine frozen statements, in the order of the conjunction:
Small n13, ZetaRight n14, Dual n15, Pins n17, FordOne n19, NonVacS2 n22, Sep n24,
ClassBound n25, S2Arith n27. Nothing is re-proved here.
-/

namespace ArcsZSPlan706

theorem plan (h13 : ArcsZSPlan.Small) (h14 : ArcsZSPlan.ZetaRight) (h15 : ArcsZSPlan.Dual)
    (h17 : ArcsZSPlan.Pins) (h19 : ArcsZSPlan.FordOne) (h22 : ArcsZSPlan.NonVacS2)
    (h24 : ArcsZSPlan.Sep) (h25 : ArcsZSPlan.ClassBound) (h27 : ArcsZSPlan.S2Arith) :
    ArcsZSPlan.Plan :=
  ⟨h13, h14, h15, h17, h19, h22, h24, h25, h27⟩

end ArcsZSPlan706
