import EnginePos

namespace EnginePosProof399
open Count Engine EnginePos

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
    ν ∣ det (u, v) (gE ν u c v d z) := by
  refine ⟨-z.2, ?_⟩
  dsimp [det, gE]
  linear_combination -ν * z.2 * h

theorem image_onto (ν u c v d : ℤ) (h : u * d - c * v = 1)
    (Q : Vec) (hQ : Primitive Q) (hdiv : ν ∣ det (u, v) Q) :
    ∃ z : Vec, Cnu ν z ∧ gE ν u c v d z = Q := by
  obtain ⟨t, ht⟩ := hdiv
  let z : Vec := (d * Q.1 - c * Q.2, -t)
  have heq : gE ν u c v d z = Q := by
    dsimp [det] at ht
    apply Prod.ext
    · dsimp [gE, z]
      linear_combination Q.1 * h - c * ht
    · dsimp [gE, z]
      linear_combination Q.2 * h - d * ht
  refine ⟨z, (primitive_image_iff ν u c v d h z).mp ?_, heq⟩
  rwa [heq]

theorem incidence_iff (ν u c v d : ℤ) (z Q : Vec) (hz : Cnu ν z) :
    ν ∣ det (gE ν u c v d z) Q ↔ ν ∣ det (u, v) Q := by
  have heq : det (gE ν u c v d z) Q =
      z.1 * det (u, v) Q + ν * (z.2 * (d * Q.1 - c * Q.2)) := by
    dsimp [det, gE]
    ring
  rw [heq]
  have hm : ν ∣ ν * (z.2 * (d * Q.1 - c * Q.2)) := dvd_mul_right ν _
  constructor
  · intro hd
    have hd' : ν ∣ z.1 * det (u, v) Q := by
      simpa only [add_sub_cancel_right] using dvd_sub hd hm
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hz.2).symm.dvd_of_dvd_mul_left hd'
  · intro hd
    exact dvd_add (dvd_mul_of_dvd_right hd z.1) hm

theorem partI : PartI := by
  intro ν u c v d h
  rcases h with ⟨hν, _, _, _, _, hdet⟩
  refine ⟨?_, image_injective ν u c v d hdet hν, image_onto ν u c v d hdet, ?_⟩
  · intro z hz
    exact ⟨(primitive_image_iff ν u c v d hdet z).mpr hz,
      image_incidence ν u c v d hdet z⟩
  · intro z Q hz hQ
    rw [incidence_iff ν u c v d z Q hz]
    constructor
    · exact image_onto ν u c v d hdet Q hQ
    · rintro ⟨w, _, rfl⟩
      exact image_incidence ν u c v d hdet w

end EnginePosProof399
