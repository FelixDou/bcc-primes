import P2Sums

namespace P2
open Reg Clean Matrix

variable (D : Setup) (AAA : Matrix (State D) (State D) ℂ)

lemma sum_entries (hsupp : JoinedSupport D AAA) (s t : State D) :
    (∑ H : Inc D s, if grp s ∩ grp t = H.1.1 then
      ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s t else 0) =
      ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s t := by
  classical
  by_cases ha : AAA s t = 0
  · simp [Nmat, ha]
  · let H0 : Inc D s := ⟨⟨grp s ∩ grp t, hsupp s t ha⟩, Finset.inter_subset_left⟩
    rw [Finset.sum_eq_single H0]
    · simp [H0]
    · intro H _ hne
      rw [if_neg]
      intro he
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      exact he.symm
    · simp

lemma row_block (x : State D → ℂ) (s : State D) (H : Inc D s) :
    (TH D AAA H.1.1 *ᵥ (fun t : Above D H.1.1 => x t.1)) ⟨s, H.2⟩ =
      ∑ t : State D, if grp s ∩ grp t = H.1.1 then
        ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s t * x t else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  apply Fintype.sum_of_injective (fun t : Above D H.1.1 => t.1) Subtype.val_injective
  · intro t ht
    rw [if_neg]
    intro he
    apply ht
    exact ⟨⟨t, he ▸ Finset.inter_subset_right⟩, rfl⟩
  · intro t
    simp only [TH]
    split_ifs <;> simp

lemma row_identity (hsupp : JoinedSupport D AAA) (x : State D → ℂ) (s : State D) :
    ((D.J : ℂ) + 1) ^ D.K * (Nmat D AAA *ᵥ x) s =
      ∑ H : Inc D s,
        (TH D AAA H.1.1 *ᵥ (fun t : Above D H.1.1 => x t.1)) ⟨s, H.2⟩ := by
  classical
  simp_rw [row_block]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h := sum_entries D AAA hsupp s t
  have hh := congrArg (fun z : ℂ => z * x t) h
  simp only [Finset.sum_mul, ite_mul, zero_mul] at hh
  simpa [mul_assoc] using hh.symm

end P2
