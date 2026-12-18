import MertensV1
import V1Reduce
import V1Main

/-!
unit: the frozen `MertensV1.V1` (node n24) from the frozen `Band.VsumPins` (node n5).
`MertensV1.V1 = Band.VsumPins ∧ V1Controls ∧ V1Bound`: the pins are the hypothesis, the controls
follow from the pins (V1Reduce), and the bound is n18's proof retargeted to `V1Bound` (V1Main).
-/

namespace MertensV1

theorem v1_root (h : Band.VsumPins) : MertensV1.V1 :=
  ⟨h, controls_of_pins h, V1Proto.v1⟩

end MertensV1
