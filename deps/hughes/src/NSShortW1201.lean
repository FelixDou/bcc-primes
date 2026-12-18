import NST3Tau1191
import NSShort1191

/-!
# NSShortW1201: `NoShiuPlan.ShortRange` from exactly `NoShiuPlan.WXTau` and `NoShiuPlan.Moments`

For `pg lean n53 --uses n41 --uses n44`. It composes the two reviewed drafts,
unchanged: `NSShort1191.shortRange_of : WXTau → Cof2T3.T3Tau → ShortRange` and
`NST3Tau1191.tau_of : Moments → Cof2T3.T3Tau`. No new mathematics, fresh namespace.
-/

namespace NSShortW1201

theorem shortRange_from (hW : NoShiuPlan.WXTau) (hM : NoShiuPlan.Moments) :
    NoShiuPlan.ShortRange :=
  NSShort1191.shortRange_of hW (NST3Tau1191.tau_of hM)

end NSShortW1201
