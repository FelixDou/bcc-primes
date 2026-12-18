import APKernel496

namespace APGeometry496
open Reg Count Dirty Matrix Engine RootDecomp479
theorem primitive_image_iff (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    Primitive (gE ν u c v d z) ↔ Cnu ν z := by
  have hcop : IsCoprime (gE ν u c v d z).1 (gE ν u c v d z).2 ↔
      IsCoprime z.1 (ν * z.2) := by
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a * u + b * v, -(a * c + b * d), ?_⟩
      dsimp [gE] at hab
      linear_combination hab
    · rintro ⟨a, b, hab⟩
      refine ⟨a * d + b * v, -a * c - b * u, ?_⟩
      dsimp [gE]
      linear_combination (a * z.1 + b * (ν * z.2)) * h + hab
  unfold Primitive Cnu
  rw [← Int.isCoprime_iff_gcd_eq_one, hcop, IsCoprime.mul_right_iff]
  simp only [Int.isCoprime_iff_gcd_eq_one]
  exact and_comm

theorem inverse_first (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    d * (gE ν u c v d z).1 - c * (gE ν u c v d z).2 = z.1 := by
  dsimp [gE]
  linear_combination z.1 * h

theorem inverse_second (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    v * (gE ν u c v d z).1 - u * (gE ν u c v d z).2 = ν * z.2 := by
  dsimp [gE]
  linear_combination ν * z.2 * h

theorem image_injective (ν u c v d : ℤ) (h : u * d - c * v = 1) (hν : ν ≠ 0) :
    Function.Injective (gE ν u c v d) := by
  intro z w heq
  apply Prod.ext
  · calc
      z.1 = d * (gE ν u c v d z).1 - c * (gE ν u c v d z).2 :=
        (inverse_first ν u c v d h z).symm
      _ = d * (gE ν u c v d w).1 - c * (gE ν u c v d w).2 := by rw [heq]
      _ = w.1 := inverse_first ν u c v d h w
  · apply mul_left_cancel₀ hν
    calc
      ν * z.2 = v * (gE ν u c v d z).1 - u * (gE ν u c v d z).2 :=
        (inverse_second ν u c v d h z).symm
      _ = v * (gE ν u c v d w).1 - u * (gE ν u c v d w).2 := by rw [heq]
      _ = ν * w.2 := inverse_second ν u c v d h w

theorem image_incidence (ν u c v d : ℤ) (h : u * d - c * v = 1) (z : Vec) :
    ν ∣ Count.det (u, v) (gE ν u c v d z) := by
  refine ⟨-z.2, ?_⟩
  dsimp [Count.det, gE]
  linear_combination -ν * z.2 * h

theorem image_onto (ν u c v d : ℤ) (h : u * d - c * v = 1)
    (Q : Vec) (hQ : Primitive Q) (hdiv : ν ∣ Count.det (u, v) Q) :
    ∃ z : Vec, Cnu ν z ∧ gE ν u c v d z = Q := by
  obtain ⟨t, ht⟩ := hdiv
  let z : Vec := (d * Q.1 - c * Q.2, -t)
  have heq : gE ν u c v d z = Q := by
    dsimp [Count.det] at ht
    apply Prod.ext
    · dsimp [gE, z]
      linear_combination Q.1 * h - c * ht
    · dsimp [gE, z]
      linear_combination Q.2 * h - d * ht
  refine ⟨z, (primitive_image_iff ν u c v d h z).mp ?_, heq⟩
  rwa [heq]

theorem incidence_iff (ν u c v d : ℤ) (z Q : Vec) (hz : Cnu ν z) :
    ν ∣ Count.det (gE ν u c v d z) Q ↔ ν ∣ Count.det (u, v) Q := by
  have heq : Count.det (gE ν u c v d z) Q =
      z.1 * Count.det (u, v) Q + ν * (z.2 * (d * Q.1 - c * Q.2)) := by
    dsimp [Count.det, gE]
    ring
  rw [heq]
  have hm : ν ∣ ν * (z.2 * (d * Q.1 - c * Q.2)) := dvd_mul_right ν _
  constructor
  · intro hd
    have hd' : ν ∣ z.1 * Count.det (u, v) Q := by
      simpa only [add_sub_cancel_right] using dvd_sub hd hm
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hz.2).symm.dvd_of_dvd_mul_left hd'
  · intro hd
    exact dvd_add (dvd_mul_of_dvd_right hd z.1) hm

theorem first_coord (ν u c v d : ℤ) (hu : u ≠ 0) (z : Vec) :
    ((gE ν u c v d z).1 : ℝ) = (u : ℝ) * tau ((ν : ℝ) * c / u) z := by
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  dsimp [gE, tau]
  push_cast
  field_simp
  <;> ring

theorem ratio (ν u c v d : ℤ) (hu : u ≠ 0) (hg : u * d - c * v = 1)
    (z w : Vec) (hq : 0 < (gE ν u c v d z).1) (hzw : Count.det z w = 1)
    (cQ dQ : ℤ) (hc : (gE ν u c v d z).1 * dQ - (gE ν u c v d z).2 * cQ = 1) :
    ∃ m : ℤ, (-ν * cQ : ℝ) / (gE ν u c v d z).1 -
      tau ((ν : ℝ) * c / u) w / tau ((ν : ℝ) * c / u) z = m := by
  have hd : (gE ν u c v d z).1 * (gE ν u c v d w).2 -
      (gE ν u c v d z).2 * (gE ν u c v d w).1 = -ν := by
    calc
      _ = -ν * (u * d - c * v) * Count.det z w := by dsimp [gE, Count.det]; ring
      _ = -ν := by rw [hg, hzw]; ring
  let h : ℤ := dQ * (gE ν u c v d w).1 - cQ * (gE ν u c v d w).2
  have hh : (gE ν u c v d w).1 + ν * cQ = h * (gE ν u c v d z).1 := by
    dsimp [h]
    linear_combination -(gE ν u c v d w).1 * hc + cQ * hd
  have hqr : ((gE ν u c v d z).1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  have hz := first_coord ν u c v d hu z
  have hw := first_coord ν u c v d hu w
  have htz : tau ((ν : ℝ) * c / u) z ≠ 0 := by
    intro he
    rw [he, mul_zero] at hz
    exact hqr hz
  have hhr : ((gE ν u c v d w).1 : ℝ) + (ν : ℝ) * cQ =
      (h : ℝ) * (gE ν u c v d z).1 := by exact_mod_cast hh
  refine ⟨-h, ?_⟩
  push_cast
  apply (div_sub_div _ _ hqr htz).trans
  apply (div_eq_iff (mul_ne_zero hqr htz)).2
  rw [hz] at hhr ⊢
  rw [hw] at hhr
  linear_combination -tau ((ν : ℝ) * c / u) z * hhr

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

end APGeometry496
