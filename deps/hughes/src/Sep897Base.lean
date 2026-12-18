import TypeIPlan

open Finset
open scoped BigOperators

namespace Sep897
noncomputable section

abbrev Mod (H : ℕ) := ZMod (2 * H + 1)

def coeff (H : ℕ) (k : Mod H) : ℂ :=
  (2 * (H : ℂ) + 1)⁻¹ * ∑ r ∈ range (H + 1), ZMod.stdAddChar (k * (r : Mod H))

lemma char_norm (H : ℕ) (x : Mod H) : ‖ZMod.stdAddChar x‖ = 1 := by
  exact Circle.norm_coe _

lemma orthog (H : ℕ) (x : Mod H) :
    ∑ k : Mod H, ZMod.stdAddChar (x * k) =
      if x = 0 then (2 * (H : ℂ) + 1) else 0 := by
  classical
  split_ifs with hx
  · simp [hx, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (2*H+1) hx)

lemma threshold (H h t : ℕ) (hh : 1 ≤ h) (hhH : h ≤ H) (ht : t ≤ H) :
    (∑ k : Mod H, coeff H k * ZMod.stdAddChar (k * (h : Mod H)) *
      ZMod.stdAddChar (-(k * (t : Mod H)))) = if h ≤ t then (1 : ℂ) else 0 := by
  classical
  have hm : (2 * (H : ℂ) + 1) ≠ 0 := by
    have : (0 : ℝ) < 2 * (H : ℝ) + 1 := by positivity
    exact_mod_cast ne_of_gt this
  have he (r : ℕ) (hr : r ∈ range (H+1)) :
      ((h : Mod H) + r - t = 0) ↔ h + r = t := by
    rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    have hr' := mem_range.mp hr
    rw [Nat.mod_eq_of_lt (by omega : h+r < 2*H+1),
      Nat.mod_eq_of_lt (by omega : t < 2*H+1)]
  calc
    _ = (2 * (H : ℂ) + 1)⁻¹ *
        ∑ r ∈ range (H+1), ∑ k : Mod H,
          ZMod.stdAddChar (((h : Mod H) + (r : Mod H) - (t : Mod H)) * k) := by
      simp only [coeff, mul_assoc, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro k hk
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    _ = ∑ r ∈ range (H+1), if h+r = t then (1 : ℂ) else 0 := by
      simp_rw [orthog]
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      simp only [he r hr]
      split_ifs <;> simp [hm]
    _ = if h ≤ t then (1 : ℂ) else 0 := by
      by_cases hht : h ≤ t
      · rw [if_pos hht]
        have hrange : t-h ∈ range (H+1) := mem_range.mpr (by omega)
        calc
          _ = ∑ r ∈ range (H+1), if r = t-h then (1 : ℂ) else 0 := by
            apply sum_congr rfl
            intro r hr
            have heq : h+r = t ↔ r = t-h := by omega
            simp only [heq]
          _ = 1 := by simp [hrange]
      · rw [if_neg hht]
        apply sum_eq_zero
        intro r hr
        rw [if_neg (by omega)]

lemma cutoff (H B a h : ℕ) (ha : 1 ≤ a) (hh : h ≤ H) :
    h ≤ min H (B / a) ↔ a*h ≤ B := by
  rw [le_min_iff, and_iff_right hh, Nat.le_div_iff_mul_le (by omega)]
  rw [Nat.mul_comm]

lemma interval (H lo hi a h : ℕ) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (ha : 1 ≤ a) (hh : 1 ≤ h) (hhH : h ≤ H) :
    (if lo ≤ a*h ∧ a*h ≤ hi then (1 : ℂ) else 0) =
      ∑ k : Mod H, coeff H k *
        (ZMod.stdAddChar (-(k * ((min H (hi/a) : ℕ) : Mod H))) -
          ZMod.stdAddChar (-(k * ((min H ((lo-1)/a) : ℕ) : Mod H)) )) *
        ZMod.stdAddChar (k * (h : Mod H)) := by
  classical
  have hu := threshold H h (min H (hi/a)) hh hhH (min_le_left _ _)
  have hl := threshold H h (min H ((lo-1)/a)) hh hhH (min_le_left _ _)
  simp only [cutoff H hi a h ha hhH] at hu
  simp only [cutoff H (lo-1) a h ha hhH] at hl
  calc
    _ = (if a*h ≤ hi then (1 : ℂ) else 0) -
          (if a*h ≤ lo-1 then (1 : ℂ) else 0) := by
      split_ifs <;> norm_num <;> omega
    _ = _ := by
      rw [← hu, ← hl, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      ring

end
end Sep897
