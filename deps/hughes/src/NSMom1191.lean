import T3Moments1099
import NoShiuPlan

/-! NSMom1191: `NoShiuPlan.Moments` from Cofactor2's T3Moments1099 (unchanged). Local build only. -/

namespace NSMom1191

theorem moments : NoShiuPlan.Moments :=
  ⟨CofT3Moments1099.fourth_moment, fun S fa ν H hfa F hF0 hF hH =>
    CofT3Moments1099.affine_transport S fa ν H hfa F hF0 hF hH⟩

end NSMom1191
