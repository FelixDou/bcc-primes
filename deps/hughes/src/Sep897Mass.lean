import Sep897Bound

open Finset
open scoped BigOperators
namespace Sep897
noncomputable section

lemma sum_mod (H : ℕ) (f : Mod H → ℝ) :
    (∑ k : Mod H, f k) = ∑ k ∈ range (2*H+1), f (k : Mod H) := by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ k : Mod H, f k) = ∑ k : Mod H, f (k.val : Mod H)
  simp only [ZMod.natCast_zmod_val]

lemma positive_mass (H : ℕ) :
    (∑ k ∈ range H, ‖coeff H ((k+1 : ℕ) : Mod H)‖) ≤ (harmonic H : ℝ)/2 := by
  calc
    _ ≤ ∑ k ∈ range H, 1 / (2 * ((k+1 : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro k hk
      exact coeff_bound H (k+1) (by omega) (by have := mem_range.mp hk; omega)
    _ = (harmonic H : ℝ)/2 := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [sum_div]
      apply sum_congr rfl
      intro k hk
      push_cast
      field_simp

lemma mass_harmonic (H : ℕ) :
    (∑ k : Mod H, ‖coeff H k‖) ≤ 1 + (harmonic H : ℝ) := by
  have href : (∑ k ∈ range H, ‖coeff H ((H+k+1 : ℕ) : Mod H)‖) =
      ∑ k ∈ range H, ‖coeff H ((k+1 : ℕ) : Mod H)‖ := by
    rw [← sum_range_reflect (fun k => ‖coeff H ((H+k+1 : ℕ) : Mod H)‖) H]
    apply sum_congr rfl
    intro k hk
    have hkH := mem_range.mp hk
    have he : ((H+(H-1-k)+1 : ℕ) : Mod H) = -((k+1 : ℕ) : Mod H) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add]
      rw [show H+(H-1-k)+1+(k+1) = 2*H+1 by omega]
      exact ZMod.natCast_self (2*H+1)
    rw [he, coeff_neg_norm]
  have hh := positive_mass H
  have hz := coeff_zero_bound H
  have hsplit := sum_range_add (fun k : ℕ => ‖coeff H ((k+1 : ℕ) : Mod H)‖) H H
  have htwo : H+H = 2*H := by omega
  simp only [htwo] at hsplit
  rw [sum_mod, sum_range_succ', hsplit]
  simp only [Nat.cast_zero]
  rw [href]
  linarith

lemma mass_bound (H : ℕ) (hH : 1 ≤ H) :
    (∑ k : Mod H, ‖2 * coeff H k‖) ≤ 4 * (1 + Real.log ((H : ℝ)+1)) := by
  have hm := mass_harmonic H
  have hh := harmonic_le_one_add_log H
  have hl : Real.log (H : ℝ) ≤ Real.log ((H : ℝ)+1) := by
    apply Real.log_le_log
    · exact_mod_cast (show 0 < H by omega)
    · linarith
  have hp : 0 ≤ Real.log ((H : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) H])
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  simp_rw [norm_mul, htwo]
  rw [← mul_sum]
  linarith

end
end Sep897
