import Split958
import CofPart954
import CofRough954
import CofRZRough954

/-! Bundle wrapper: `CofPlan.Split` from the node `CofPlan.RoughIdentity` (--uses), with SRPart,
SRRough and RZRough proved inside by the unchanged proofs of Cofactor (cof n62, n90, n93). -/

namespace B1197SplitU

theorem split_of (hR : CofPlan.RoughIdentity) : CofPlan.Split :=
  Split958.split hR CofPart954.srPart (CofRZRough954.rzRough (CofRough954.srRough CofPart954.srPart))

end B1197SplitU
