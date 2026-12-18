import EnginePos

namespace EnginePosIIIProof
open Reg Count Dirty Matrix Engine EnginePos

theorem first_coord (ν u c v d : ℤ) (hu : u ≠ 0) (z : Vec) :
    ((gE ν u c v d z).1 : ℝ) = (u : ℝ) * tau ((ν : ℝ) * c / u) z := by
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  dsimp [gE, tau]
  push_cast
  field_simp
  <;> ring

theorem ratio (ν u c v d : ℤ) (hu : u ≠ 0) (hg : u * d - c * v = 1)
    (z w : Vec) (hq : 0 < (gE ν u c v d z).1) (hzw : det z w = 1)
    (cQ dQ : ℤ) (hc : (gE ν u c v d z).1 * dQ - (gE ν u c v d z).2 * cQ = 1) :
    ∃ m : ℤ, (-ν * cQ : ℝ) / (gE ν u c v d z).1 -
      tau ((ν : ℝ) * c / u) w / tau ((ν : ℝ) * c / u) z = m := by
  have hd : (gE ν u c v d z).1 * (gE ν u c v d w).2 -
      (gE ν u c v d z).2 * (gE ν u c v d w).1 = -ν := by
    calc
      _ = -ν * (u * d - c * v) * det z w := by dsimp [gE, Count.det]; ring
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

theorem partIII : EnginePos.PartIII := by
  intro ν u c v d hyp
  obtain ⟨hν, hu, hv, hc0, hcu, hg⟩ := hyp
  have hu0 : u ≠ 0 := by omega
  constructor
  · intro z w hz hq hzw cQ dQ hcd
    exact ratio ν u c v d hu0 hg z w hq hzw cQ dQ hcd
  · intro cQ dQ hcd
    obtain ⟨m, hm⟩ := ratio ν u c v d hu0 hg (1, 0) (0, 1) (by dsimp [gE]; omega)
      (by norm_num [Count.det]) cQ dQ (by simpa [gE] using hcd)
    refine ⟨m, ?_⟩
    convert hm using 1 <;> simp [gE, tau] <;> ring

end EnginePosIIIProof
