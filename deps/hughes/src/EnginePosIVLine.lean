import EnginePos
namespace EnginePosIVLine
open Reg Count Dirty Matrix Engine EnginePos

theorem line_eq_iff (p : ℕ) [Fact p.Prime] (x y a b : ZMod p)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    lineZ p x y = lineZ p a b ↔ b * x - a * y = 0 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not_intro hy)
    by_cases hb : b = 0
    · simp [lineZ, hy, hb]
    · simp [lineZ, hy, hb, mul_ne_zero hb hx]
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not_intro hb)
      simp [lineZ, hy, hb, mul_ne_zero ha hy]
    · simp only [lineZ, if_neg hy, if_neg hb, Option.some.injEq]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hy hb]
      constructor <;> intro h <;> linear_combination h

theorem primitive_nonzero (p : ℕ) [Fact p.Prime] (z : Vec) (hz : Primitive z) :
    (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0 := by
  by_contra h
  push_neg at h
  have he := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at he
  have her := congrArg (fun t : ℤ => (t : ZMod p)) he
  push_cast at her
  simp [h.1, h.2] at her

theorem divisibility (ν u c v d : ℤ) (hg : u * d - c * v = 1)
    (p : ℕ) [Fact p.Prime] (hν : ¬ (p : ℤ) ∣ ν) (z : Vec) (hz : Primitive z) :
    (p : ℤ) ∣ (gE ν u c v d z).1 ↔ lineP p z = ellP p ν u c := by
  have hν0 : (ν : ZMod p) ≠ 0 := fun h => hν ((ZMod.intCast_zmod_eq_zero_iff_dvd ν p).1 h)
  have hrow : (ν : ZMod p) * (c : ZMod p) ≠ 0 ∨ (u : ZMod p) ≠ 0 := by
    by_cases hu : (u : ZMod p) = 0
    · left
      apply mul_ne_zero hν0
      intro hc
      have he := congrArg (fun t : ℤ => (t : ZMod p)) hg
      push_cast at he
      simp [hu, hc] at he
    · exact Or.inr hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((u * z.1 - ν * c * z.2 : ℤ) : ZMod p) = 0 ↔
    lineZ p (z.1 : ZMod p) (z.2 : ZMod p) = lineZ p ((ν * c : ℤ) : ZMod p) (u : ZMod p)
  push_cast
  exact (line_eq_iff p _ _ _ _ (primitive_nonzero p z hz) hrow).symm
end EnginePosIVLine
