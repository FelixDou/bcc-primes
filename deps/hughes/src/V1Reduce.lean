import MertensV1

/-!
unit: the controls of the frozen `MertensV1.V1` (node n24) follow from the pins
`Band.VsumPins` (node n5), through pin (5), `c * w ≤ w → Band.Vsum c w = 0`.
-/

namespace MertensV1

/-- The controls follow from the pins. -/
theorem controls_of_pins (h : Band.VsumPins) : V1Controls := by
  obtain ⟨-, -, -, -, -, -, -, hempty, -, -⟩ := h
  refine ⟨?_, ?_⟩
  · rintro ⟨v0, hv0, hall⟩
    have h0 : Band.Vsum 2 0 = 0 := hempty 2 0 (by norm_num)
    have := hall 0
    linarith
  · rintro ⟨v0, W0, hv0, hall⟩
    have h1 : Band.Vsum 1 W0 = 0 := hempty 1 W0 (by norm_num)
    have := hall W0 le_rfl
    linarith

end MertensV1
