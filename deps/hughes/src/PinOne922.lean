import RoughPins

/-! Proof of the pin `RoughPins.RZOne` (Rough n9). -/

namespace PinOne922

theorem rzOne : RoughPins.RZOne := by
  intro Z
  unfold ArcsMS.RZ
  rw [ite_eq_left]
  intro p hp
  simp at hp

end PinOne922
