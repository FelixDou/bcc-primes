import NoShiuPins

/-! Proof of the frozen pin `NoShiuPins.MainImp` (NoShiu): `NoShiu.Main → Cof.Main`.
`Cof.Main` has the five hypotheses of `NoShiu.Main`, in the same order, followed by `Cof.ShiuTau3`, and the same
conclusion `Cof.CofBody`; the proof ignores the extra hypothesis. -/

namespace PinMain1192

theorem main_imp : NoShiuPins.MainImp :=
  fun h hEng hTI hAp hRough hV _ => h hEng hTI hAp hRough hV

end PinMain1192
