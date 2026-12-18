import MvIntegral659
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace MV659

/-- The frozen mean-value target; the paper 1062-1065 and 1111. -/
theorem main (h : ArcsMVPlan.OffDiag) : ArcsMV.MV := mean_value_from_rows h


end MV659
