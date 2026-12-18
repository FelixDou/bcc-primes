import Trunc1085E

/-!
# unit, part F: the coefficient of `T1 - T2` minus its truncation.
-/

namespace Trunc1085

open Dirty EngineEnd Finset

section T12F

variable (x κ : ℝ) (fa : ℕ) (ν : ℤ)

theorem t1_conv (n : ℕ) : Cof2Plan.t1 x κ n =
    ∑ d ∈ n.divisors, αf x κ d * (ArcsMS.RZ (Rough.Zc x κ) (n / d) * Real.log ((n / d : ℕ) : ℝ)) := by
  unfold Cof2Plan.t1
  apply Finset.sum_congr rfl
  intro d _
  rw [αf_apply]; split_ifs <;> ring

theorem t2_conv (n : ℕ) : Cof2Plan.t2 x κ n =
    ∑ d ∈ n.divisors, αf x κ d * ∑ l ∈ (n / d).divisors,
      lamf x κ l * ArcsMS.RZ (Rough.Zc x κ) (n / d / l) := by
  unfold Cof2Plan.t2
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [αf_apply, lamf_apply, ite_and]; split_ifs <;> ring

theorem RZ_zero_of_dvd {Z : ℝ} {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : m ≠ 0)
    (hpZ : (p : ℝ) ≤ Z) : ArcsMS.RZ Z m = 0 := by
  unfold ArcsMS.RZ
  rw [if_neg]
  intro h
  exact absurd (h p (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩)) (not_lt.2 hpZ)

/-- `t1(n) = t2(n) = 0` when `(n, M0) > 1` and `M0 ≤ Z`. -/
theorem t12_vanish {n : ℕ} (hn : n ≠ 0) (hc : ¬ Nat.Coprime n (Cof2Plan.M0 fa ν)) (hfa : 1 ≤ fa)
    (hν : ν ≠ 0) (hMZ : ((Cof2Plan.M0 fa ν : ℕ) : ℝ) ≤ Rough.Zc x κ) :
    Cof2Plan.t1 x κ n = 0 ∧ Cof2Plan.t2 x κ n = 0 := by
  obtain ⟨p, hp, hpn, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
  have hM : Cof2Plan.M0 fa ν ≠ 0 := by
    simp only [Cof2Plan.M0]
    have : ν.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hν
    positivity
  have hpZ : (p : ℝ) ≤ Rough.Zc x κ :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hpM) hMZ
  constructor
  · rw [t1_conv]
    apply Finset.sum_eq_zero
    intro d hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hdn := Nat.dvd_of_mem_divisors hd
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hd0)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.2 h0)
    have hsplit : p ∣ d * (n / d) := by rw [Nat.mul_div_cancel' hdn]; exact hpn
    rcases (Nat.Prime.dvd_mul hp).1 hsplit with h | h
    · rw [αf_apply, RZ_zero_of_dvd hp h hd0 hpZ]; split_ifs <;> simp
    · rw [RZ_zero_of_dvd hp h hk0 hpZ]; ring
  · rw [t2_conv]
    apply Finset.sum_eq_zero
    intro d hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hd)
    have hdn := Nat.dvd_of_mem_divisors hd
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hd0)] at h0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (not_le.2 h0)
    have hsplit : p ∣ d * (n / d) := by rw [Nat.mul_div_cancel' hdn]; exact hpn
    rcases (Nat.Prime.dvd_mul hp).1 hsplit with h | h
    · rw [αf_apply, RZ_zero_of_dvd hp h hd0 hpZ]; split_ifs <;> simp
    · rw [Finset.sum_eq_zero, mul_zero]
      intro l hl
      have hl0 : l ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hl)
      have hlk := Nat.dvd_of_mem_divisors hl
      have hkl0 : n / d / l ≠ 0 := by
        intro h0; rw [Nat.div_eq_zero_iff_lt (Nat.pos_of_ne_zero hl0)] at h0
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hlk) (not_le.2 h0)
      have hsplit2 : p ∣ l * (n / d / l) := by rw [Nat.mul_div_cancel' hlk]; exact h
      rcases (Nat.Prime.dvd_mul hp).1 hsplit2 with h2 | h2
      · rw [lamf_apply, RZ_zero_of_dvd hp h2 hl0 hpZ]; split_ifs <;> simp
      · rw [RZ_zero_of_dvd hp h2 hkl0 hpZ]; ring

end T12F

end Trunc1085
