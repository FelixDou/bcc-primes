import Chi4Alt1386

namespace Chi4Recip1386
open Finset Filter Chi4Alt1386
open scoped Topology

lemma recip_antitone : Antitone (fun i : ℕ => 1 / (2*(i:ℝ)+1)) := by
  intro i j hij
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 1

lemma recip_sum (N : ℕ) :
    (∑ m ∈ Icc 1 N, ((ZMod.χ₄ m : ℤ) : ℝ) / (m:ℝ)) =
      ∑ i ∈ range ((N+1)/2), (-1:ℝ)^i / (2*(i:ℝ)+1) := by
  simpa [c, div_eq_mul_inv, Nat.cast_add, Nat.cast_mul] using
    sum_all (fun m => (m:ℝ)⁻¹) N

theorem main : SqTwistPlan.Chi4Recip := by
  refine ⟨Real.pi/4, ?_, ?_⟩
  · linarith [Real.pi_gt_three]
  intro z hz
  rw [recip_sum]
  have herr := alt_error (fun i : ℕ => 1/(2*(i:ℝ)+1)) recip_antitone
    (fun _ => by positivity) (L := Real.pi/4)
    (by simpa [div_eq_mul_inv] using Real.tendsto_sum_pi_div_four) ((⌊z⌋₊+1)/2)
  simp only [mul_one_div] at herr
  refine herr.trans ?_
  apply one_div_le_one_div_of_le (by linarith)
  have hnat : ⌊z⌋₊+1 ≤ 2*((⌊z⌋₊+1)/2)+1 := by omega
  have hc : (⌊z⌋₊:ℝ)+1 ≤ 2*(((⌊z⌋₊+1)/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
  exact (Nat.lt_floor_add_one z).le.trans hc

end Chi4Recip1386
