import HalfProof723

namespace Proof723
open ArcsMS Complex Finset

 theorem interval_pin (a b : ℝ) (ha : 0 < a) (l : ℕ) :
    l ∈ Icc ⌈a⌉₊ ⌊b⌋₊ ↔ a ≤ (l : ℝ) ∧ (l : ℝ) ≤ b := by
  rw [Finset.mem_Icc, Nat.ceil_le]
  by_cases hb : 0 ≤ b
  · rw [Nat.le_floor_iff hb]
  · have hb' : b < 0 := lt_of_not_ge hb
    rw [Nat.floor_of_nonpos hb'.le]
    constructor
    · rintro ⟨hal, hl⟩
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst l
      norm_num at hal
      linarith
    · rintro ⟨_, hlb⟩
      have hln : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith

 theorem pins : ArcsMSPins.Pins := by
  refine ⟨by norm_num, ?_, ?_, hurwitz_half_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold KhaleZF
    norm_num
  · unfold FordHurwitz
    norm_num
  · intro s
    rw [AddCircle.coe_period (1 : ℝ), HurwitzZeta.hurwitzZeta_zero]
  · intro q _ j
    exact ZMod.toAddCircle_apply j
  · intro q _ χ s
    rfl
  · intro q χ n hn
    apply MulChar.map_nonunit
    intro hu
    rw [ZMod.isUnit_iff_coprime] at hu
    change Nat.gcd n q = 1 at hu
    omega
  · intro Z
    simp [RZ]
  · have h6 : Nat.primeFactors 6 = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      decide
    norm_num [RZ, h6]
  · have h15 : Nat.primeFactors 15 = {3, 5} := by
      rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_three.primeFactors, (show Nat.Prime 5 by norm_num).primeFactors]
      decide
    norm_num [RZ, h15]
  · exact interval_pin
  · intro m q χ t
    rw [Nat.ceil_natCast, Nat.floor_natCast, Finset.Icc_self, Finset.sum_singleton]
  · intro m x κ q χ t
    rw [Nat.ceil_natCast, Nat.floor_natCast, Finset.Icc_self, Finset.sum_singleton]

end Proof723
