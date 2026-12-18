import RoughPins

/-! Proof of the pin `RoughPins.CZPins` (Rough n12). -/

namespace PinCZ922

theorem czPins : RoughPins.CZPins := by
  refine ⟨?_, ?_⟩
  · intro Z hZ
    unfold Rough.cZ
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hfl : ⌊Z⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast hZ)
    have := hp.2.two_le
    omega
  · unfold Rough.cZ
    have hf : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_ofNat 2
    rw [hf]
    have hs : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
    rw [hs, Finset.prod_singleton]
    norm_num

end PinCZ922
