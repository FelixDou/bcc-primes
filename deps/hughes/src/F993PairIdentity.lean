import TypeIPieces972
noncomputable section
open Finset CofTypeI959
namespace F993PairIdentity

theorem reciprocal_totient_mul (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (A B : ℝ) :
    A * B / ((d * e).totient : ℝ) =
      A * B / ((d.totient : ℝ) * e.totient) * ((d.gcd e).totient / (d.gcd e : ℝ)) := by
  have hd0 : 0 < d := hd
  have he0 : 0 < e := he
  have hφd : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
  have hφe : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he0).ne'
  have hφde : ((d * e).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd0 he0)).ne'
  have hg : (d.gcd e : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left e hd0).ne'
  have h : ((d.gcd e).totient : ℝ) * (d * e).totient =
      (d.totient : ℝ) * e.totient * (d.gcd e : ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul d e
  field_simp
  linear_combination -A * B * h

theorem dsum_as_aU (x κ : ℝ) (N : ℕ) :
    Rough.Dsum x κ N = ∑ d ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊,
      if Nat.Coprime d N then CofPlan.aU x κ d / (d.totient : ℝ) else 0 := by
  by_cases hU : 0 ≤ x ^ (1 / 5 : ℝ)
  · unfold Rough.Dsum
    rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    have hdf : (d : ℝ) ≤ (⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hd).2
    have hdU : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) := hdf.trans (Nat.floor_le hU)
    simp only [CofPlan.aU, CofPlan.muLe, ite_eq_left hdU, CofPlan.mu]
    split_ifs <;> ring
  · have hf : ⌊x ^ (1 / 5 : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    simp only [Rough.Dsum, hf]
    norm_num

theorem pair_identity (x κ : ℝ) (N : ℕ) :
    pairSum x κ N = Rough.Dsum x κ N ^ 2 + pairCorrection x κ N := by
  let S := Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊
  have hsquare : Rough.Dsum x κ N ^ 2 = ∑ d ∈ S, ∑ e ∈ S,
      if Nat.Coprime (d * e) N then
        CofPlan.aU x κ d * CofPlan.aU x κ e / ((d.totient : ℝ) * e.totient) else 0 := by
    rw [dsum_as_aU, pow_two, Finset.sum_mul_sum]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all [div_mul_div_comm]
  rw [hsquare]
  unfold pairSum pairCorrection
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases hN : Nat.Coprime (d * e) N
  · simp only [ite_eq_left hN]
    rw [reciprocal_totient_mul d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1]
    ring
  · simp [hN]

theorem main : PairIdentity := pair_identity

end F993PairIdentity
