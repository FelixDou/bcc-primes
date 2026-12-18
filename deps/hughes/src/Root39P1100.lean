import Cof2PlanBRoot

/-!
# unit: `Cof2.Main` (n39) from the seven frozen plan statements

Fresh module `Root39P1100`, fresh namespace `Cof2Root39P1100`. The declaration's type is literally the seven
statements of n37, n58, n62, n60, n47, n49, n52 (in that order) implying n39's frozen `Cof2.Main`, so it fits
`pg lean n39 --uses n37 --uses n58 --uses n62 --uses n60 --uses n47 --uses n49 --uses n52`. Its body is the
local decomposition `Cof2PlanBRoot.root : Cof2PlanB.Root` (n64's attached file, unchanged, sha256 602b6554...),
applied to the seven hypotheses (note on n64: not `Cof2PlanB.Root` with the premises repeated).
-/

namespace Cof2Root39P1100

/-- n39 from n37, n58, n62, n60, n47, n49, n52. -/
theorem main (h1 : Cof2Plan.Vaughan) (h2 : Cof2Plan.PrimePower) (h3 : Cof2PlanB.ModelTypeI)
    (h4 : Cof2Plan.T12Trunc) (h5 : Cof2Plan.T3Engine) (h6 : Cof2Plan.T12TypeI) (h7 : Cof2Plan.VrMain) :
    Cof2.Main :=
  Cof2PlanBRoot.root h1 h2 h3 h4 h5 h6 h7

end Cof2Root39P1100
