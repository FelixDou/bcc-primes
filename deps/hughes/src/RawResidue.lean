import DirtyDefs

/-! Prototype. Projective residue step of the paper 802,
in pairwise form: two rows of one column that put the same line at `p*` have `h₁ ≡ h₂ (mod p*)`.
No primitivity of `z` and no explicit `h_*` is needed. -/

namespace Dirty
namespace RawProto

open Reg Count

/-- Equal lines at `p` (DirtyDefs chart) force `p ∣ det z₁ z₂`. -/
theorem lineP_eq_dvd_det (p : ℕ) [Fact p.Prime] (z1 z2 : Vec) (h : lineP p z1 = lineP p z2) :
    (p : ℤ) ∣ det z1 z2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold lineP at h
  simp only [det]
  push_cast
  by_cases h1 : ((z1.2 : ℤ) : ZMod p) = 0 <;> by_cases h2 : ((z2.2 : ℤ) : ZMod p) = 0
  · rw [h1, h2]; ring
  · simp [h1, h2] at h
  · simp [h1, h2] at h
  · simp only [h1, h2, ite_false, Option.some.injEq] at h
    have e : (z1.1 : ZMod p) * (z2.2 : ZMod p) = (z2.1 : ZMod p) * (z1.2 : ZMod p) := by
      calc (z1.1 : ZMod p) * (z2.2 : ZMod p)
          = ((z1.1 : ZMod p) * (z1.2 : ZMod p)⁻¹) * (z1.2 : ZMod p) * (z2.2 : ZMod p) := by
            rw [mul_assoc (z1.1 : ZMod p), inv_mul_cancel₀ h1, mul_one]
        _ = ((z2.1 : ZMod p) * (z2.2 : ZMod p)⁻¹) * (z1.2 : ZMod p) * (z2.2 : ZMod p) := by rw [h]
        _ = (z2.1 : ZMod p) * (z1.2 : ZMod p) := by
            rw [mul_assoc, mul_assoc, mul_comm (z1.2 : ZMod p), ← mul_assoc ((z2.2 : ZMod p)⁻¹),
              inv_mul_cancel₀ h2, one_mul]
    linear_combination e

/-- With `det z' w = 1`, `zₖ = jₖ w + hₖ z'`, `jₖ ≡ P (mod p)` and `p ∤ P`, `p ∣ det z₁ z₂` forces
`p ∣ h₁ - h₂`. -/
theorem residue (p : ℕ) (hp : p.Prime) (z' w z1 z2 : Vec) (j1 j2 h1 h2 P : ℤ)
    (hw : det z' w = 1) (hz1 : z1 = j1 • w + h1 • z') (hz2 : z2 = j2 • w + h2 • z')
    (hd : (p : ℤ) ∣ det z1 z2) (hj1 : (p : ℤ) ∣ j1 - P) (hj2 : (p : ℤ) ∣ j2 - P)
    (hP : ¬ (p : ℤ) ∣ P) : (p : ℤ) ∣ h1 - h2 := by
  have key : det z1 z2 = h1 * j2 - j1 * h2 := by
    subst hz1 hz2
    obtain ⟨a, b⟩ := z'
    obtain ⟨c, d⟩ := w
    simp only [det, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hw ⊢
    linear_combination (h1 * j2 - j1 * h2) * hw
  have h3 : (p : ℤ) ∣ P * (h1 - h2) := by
    have e : P * (h1 - h2) = det z1 z2 - h1 * (j2 - P) + h2 * (j1 - P) := by rw [key]; ring
    rw [e]
    exact dvd_add (dvd_sub hd (dvd_mul_of_dvd_right hj2 _)) (dvd_mul_of_dvd_right hj1 _)
  rcases Int.Prime.dvd_mul' hp h3 with h | h
  · exact absurd h hP
  · exact h

/-- The residue step against the frozen chart: same line at `p` ⇒ `h₁ ≡ h₂ (mod p)`. -/
theorem residue_line (p : ℕ) (hp : p.Prime) (z' w z1 z2 : Vec) (j1 j2 h1 h2 P : ℤ)
    (hw : det z' w = 1) (hz1 : z1 = j1 • w + h1 • z') (hz2 : z2 = j2 • w + h2 • z')
    (hl : lineP p z1 = lineP p z2) (hj1 : (p : ℤ) ∣ j1 - P) (hj2 : (p : ℤ) ∣ j2 - P)
    (hP : ¬ (p : ℤ) ∣ P) : (p : ℤ) ∣ h1 - h2 := by
  have : Fact p.Prime := ⟨hp⟩
  exact residue p hp z' w z1 z2 j1 j2 h1 h2 P hw hz1 hz2 (lineP_eq_dvd_det p z1 z2 hl) hj1 hj2 hP

end RawProto
end Dirty
