import TypeIPieces972

open Classical Finset Dirty EngineEnd ArcsAL

namespace Audit983

/-- one tuple value `v` coprime to `m`: only the class `c = v % m` survives. -/
theorem one_tuple (ξ γ : ℕ → ℂ) (m N v : ℕ) (ν : ℤ) (hm : 1 ≤ m) (hv : Nat.Coprime v m) :
    (∑ c ∈ (range m).filter (fun c => Nat.Coprime c m),
      (if v ∣ N then CofTypeI959.classXi m c ξ v * CofTypeI959.classGamma m c ν γ (N / v) else 0)) =
    if (N : ℤ) ≡ ν [ZMOD (m : ℤ)] then (if v ∣ N then ξ v * γ (N / v) else 0) else 0 := by
  by_cases hd : v ∣ N
  · simp only [hd, if_true]
    have hmpos : 0 < m := hm
    have hmem : v % m ∈ (range m).filter (fun c => Nat.Coprime c m) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt v hmpos, ?_⟩
      unfold Nat.Coprime
      rw [← Nat.gcd_rec m v, Nat.gcd_comm]
      exact hv
    rw [Finset.sum_eq_single_of_mem (v % m) hmem]
    · -- the surviving class
      have hx : ((v : ℤ) ≡ ((v % m : ℕ) : ℤ) [ZMOD (m : ℤ)]) := by
        rw [Int.natCast_mod]
        exact (Int.mod_modEq _ _).symm
      have hxi : CofTypeI959.classXi m (v % m) ξ v = ξ v := by
        unfold CofTypeI959.classXi
        rw [if_pos hx]
      have hprod : ((v % m : ℕ) : ℤ) * ((N / v : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (m : ℤ)] := by
        have h1 : ((v % m : ℕ) : ℤ) * ((N / v : ℕ) : ℤ) ≡ (v : ℤ) * ((N / v : ℕ) : ℤ) [ZMOD (m : ℤ)] :=
          Int.ModEq.mul_right _ hx.symm
        have h2 : (v : ℤ) * ((N / v : ℕ) : ℤ) = (N : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
        rw [h2] at h1
        exact h1
      unfold CofTypeI959.classGamma
      rw [hxi]
      by_cases hN : (N : ℤ) ≡ ν [ZMOD (m : ℤ)]
      · rw [if_pos (hprod.trans hN), if_pos hN]
      · rw [if_neg (fun h => hN (hprod.symm.trans h)), if_neg hN, mul_zero]
    · -- every other unit class vanishes
      intro c hc hne
      rw [Finset.mem_filter, Finset.mem_range] at hc
      have hxi : CofTypeI959.classXi m c ξ v = 0 := by
        unfold CofTypeI959.classXi
        rw [if_neg]
        intro h
        apply hne
        have h' : ((v % m : ℕ) : ℤ) = ((c % m : ℕ) : ℤ) := by
          rw [Int.natCast_mod, Int.natCast_mod]
          exact h
        have h'' : v % m = c % m := by exact_mod_cast h'
        rw [Nat.mod_eq_of_lt hc.1] at h''
        exact h''.symm
      rw [hxi, zero_mul]
  · simp only [hd, if_false, Finset.sum_const_zero]
    split_ifs <;> rfl

theorem residueClasses : CofTypeI959.ResidueClasses := by
  intro X ξ γ m N ν hm hcop
  unfold TypeI.Fb
  rw [Finset.sum_comm]
  have key : ∀ a : Tup X,
      (∑ c ∈ (range m).filter (fun c => Nat.Coprime c m),
        (if TypeI.av a ∣ N then CofTypeI959.classXi m c ξ (TypeI.av a) *
            CofTypeI959.classGamma m c ν γ (N / TypeI.av a) else 0)) =
      if (N : ℤ) ≡ ν [ZMOD (m : ℤ)] then
        (if TypeI.av a ∣ N then ξ (TypeI.av a) * γ (N / TypeI.av a) else 0) else 0 :=
    fun a => one_tuple ξ γ m N (TypeI.av a) ν hm (hcop a)
  rw [Finset.sum_congr rfl (fun a _ => key a)]
  by_cases hN : (N : ℤ) ≡ ν [ZMOD (m : ℤ)]
  · simp only [hN, if_true]
  · simp only [hN, if_false, Finset.sum_const_zero]

end Audit983

