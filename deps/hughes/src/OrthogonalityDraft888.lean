import CharacterSort888

namespace TypeIPricing888

open Classical Finset DirichletCharacter TypeI

noncomputable section

def primitiveBlock (s : Finset ℕ) (a : ℕ → ℂ) (ν : ℤ) (r y : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
    (starRingEnd ℂ) (ψ (ν : ZMod r)) *
      ∑ N ∈ s, if Nat.Coprime y N then a N * ψ (N : ZMod r) else 0

theorem progression_primitive_filtered (y : ℕ) (hy : 1 ≤ y) (ν : ℤ)
    (hν : Nat.Coprime y ν.natAbs) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N =
      (y.totient : ℂ)⁻¹ * ∑ r ∈ y.divisors, primitiveBlock s a ν r y := by
  rw [progression_primitive y hy ν hν s a]
  congr 1
  rw [Finset.sum_subtype y.divisors (fun _ => Iff.rfl) (fun r => primitiveBlock s a ν r y)]
  apply Finset.sum_congr rfl
  intro r _
  exact (Finset.sum_subtype _ (by intro ψ; simp)
    (fun ψ : DirichletCharacter ℂ r.1 => (starRingEnd ℂ) (ψ (ν : ZMod r.1)) *
      ∑ N ∈ s, if Nat.Coprime y N then a N * ψ (N : ZMod r.1) else 0)).symm

theorem sum_divisors_as_interval (y Q : ℕ) (hy : 1 ≤ y) (hyQ : y ≤ Q)
    (b : ℕ → ℂ) :
    ∑ r ∈ y.divisors, b r = ∑ r ∈ Icc 1 Q, if r ∣ y then b r else 0 := by
  have hs : (Icc 1 Q).filter (fun r => r ∣ y) = y.divisors := by
    ext r
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdiv⟩
      exact ⟨hdiv, by omega⟩
    · rintro ⟨hdiv, _⟩
      refine ⟨⟨?_, (Nat.le_of_dvd hy hdiv).trans hyQ⟩, hdiv⟩
      exact Nat.one_le_iff_ne_zero.mpr (by intro h; subst r; simp at hdiv; omega)
  rw [← hs, Finset.sum_filter]

theorem interval_as_range (Q : ℕ) (b : ℕ → ℂ) :
    ∑ r ∈ Icc 1 Q, b r = ∑ j ∈ range Q, b (j + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  change (∑ k ∈ range (Q + 1 - 1), b (1 + k)) = _
  simp only [Nat.add_sub_cancel, Nat.add_comm]

theorem vr_as_sum (Q : ℕ) (W : ℕ → ℂ) (r N : ℕ) :
    Vr Q W r N = ∑ y ∈ Icc 1 Q,
      if r ∣ y ∧ Nat.Coprime y N then W y / (y.totient : ℂ) else 0 := by
  simp only [Vr, Finset.sum_filter, Complex.ofReal_natCast]

theorem weighted_progression (Q : ℕ) (W : ℕ → ℂ) (ν : ℤ)
    (hW : ∀ y : ℕ, W y ≠ 0 → Nat.Coprime y ν.natAbs)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∑ y ∈ Icc 1 Q, W y *
      ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N) =
      ∑ r ∈ Icc 1 Q,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ (ν : ZMod r)) *
            ∑ N ∈ s, a N * ψ (N : ZMod r) * Vr Q W r N := by
  calc
    _ = ∑ y ∈ Icc 1 Q, (W y / (y.totient : ℂ)) *
        ∑ r ∈ Icc 1 Q, if r ∣ y then primitiveBlock s a ν r y else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hw : W y = 0
      · simp [hw]
      · rw [progression_primitive_filtered y (mem_Icc.mp hy).1 ν (hW y hw) s a,
          sum_divisors_as_interval y Q (mem_Icc.mp hy).1 (mem_Icc.mp hy).2]
        simp only [div_eq_mul_inv, mul_assoc]
    _ = ∑ r ∈ Icc 1 Q, ∑ y ∈ Icc 1 Q,
        if r ∣ y then (W y / (y.totient : ℂ)) * primitiveBlock s a ν r y else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [primitiveBlock, vr_as_sum]
      simp_rw [Finset.mul_sum, Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro N _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp_all; ring

theorem orthogonality_local : TypeIPlan.Orthogonality := by
  intro X Q W ν ξ γ lo hi hW
  rw [TLeft, TMain, Nat.floor_natCast]
  calc
    _ = ∑ r ∈ Icc 1 Q,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ (ν : ZMod r)) *
            ∑ N ∈ Icc lo hi, Fb X ξ γ N * ψ (N : ZMod r) * Vr Q W r N :=
      weighted_progression Q W ν hW (Icc lo hi) (Fb X ξ γ)
    _ = _ := interval_as_range Q (fun r =>
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
        (starRingEnd ℂ) (ψ (ν : ZMod r)) *
          ∑ N ∈ Icc lo hi, Fb X ξ γ N * ψ (N : ZMod r) * Vr Q W r N)


end

end TypeIPricing888
