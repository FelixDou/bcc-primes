import RoughPins

/-! Proof of the pin `RoughPins.RZZero` (Rough n10). -/

namespace PinZero922

theorem rzZero : RoughPins.RZZero := by
  refine ⟨?_, ?_⟩
  · intro Z d p hd hp hpd hpZ
    unfold ArcsMS.RZ
    rw [ite_eq_right]
    intro h
    have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩
    exact absurd (h p hmem) (not_lt.mpr hpZ)
  · intro Z
    unfold ArcsMS.RZ
    rw [ite_eq_left]
    intro p hp
    simp at hp

end PinZero922
