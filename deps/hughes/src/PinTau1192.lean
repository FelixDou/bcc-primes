import NoShiuPins

/-! Proof of the frozen pin `NoShiuPins.Tau3Values` (NoShiu): `τ(1)^3 = 1`, `τ(12)^3 = 216`,
`τ(360)^3 = 13824` as reals, `τ(n) = (Nat.divisors n).card`. The cardinalities `1`, `6`, `24` are computed by
`decide`; the cubes by `norm_num`. -/

namespace PinTau1192

theorem card_divisors_one : (Nat.divisors 1).card = 1 := by decide

theorem card_divisors_twelve : (Nat.divisors 12).card = 6 := by decide

theorem card_divisors_360 : (Nat.divisors 360).card = 24 := by decide

theorem tau3_values : NoShiuPins.Tau3Values := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_divisors_one]; norm_num
  · rw [card_divisors_twelve]; norm_num
  · rw [card_divisors_360]; norm_num

end PinTau1192
