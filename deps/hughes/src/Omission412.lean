import EngineBParts

namespace EngineBProof412
open scoped BigOperators
open Dirty EngineBParts

theorem omission_mem (X : Data) (G : Finset (Site X)) (d : ℕ) :
    d ∈ omissions X G ↔ IsOmission X G d := by
  classical
  simp only [omissions, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_filter,
    IsOmission]
  constructor
  · rintro ⟨o, ho, hd⟩
    exact ⟨o, ho, hd.symm⟩
  · rintro ⟨o, ho, hd⟩
    exact ⟨o, ho, hd.symm⟩

theorem omission_pos (X : Data) (G : Finset (Site X)) (d : ℕ)
    (hd : d ∈ omissions X G) : 0 < d := by
  classical
  obtain ⟨o, _, rfl⟩ := (omission_mem X G d).mp hd
  apply Finset.prod_pos
  intro q _
  exact (Finset.mem_filter.mp q.2.property).2.pos

theorem omission_card (X : Data) (G : Finset (Site X))
    (hG : Reg.IsG (setup X) G) : (omissions X G).card ≤ (X.J + 1) ^ X.K := by
  classical
  calc
    (omissions X G).card ≤
        (Fintype.piFinset (fun i : Fin X.K => G.filter (fun q => q.1 = i))).card :=
      Finset.card_image_le
    _ = ∏ i : Fin X.K, (G.filter (fun q => q.1 = i)).card := Fintype.card_piFinset _
    _ = ∏ _i : Fin X.K, (X.J + 1) := by
      apply Finset.prod_congr rfl
      intro i _
      exact hG i
    _ = (X.J + 1) ^ X.K := by simp

theorem omission_empty (X : Data) : omissions X ∅ = if X.K = 0 then {1} else ∅ := by
  classical
  split_ifs with hK
  · haveI : IsEmpty (Fin X.K) := by rw [hK]; infer_instance
    ext d
    rw [omission_mem]
    simp only [IsOmission, Finset.empty_sdiff, Finset.prod_empty, Finset.mem_singleton]
    constructor
    · rintro ⟨o, _, hd⟩
      exact hd
    · intro hd
      exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, hd⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨o, ho, _⟩ := (omission_mem X ∅ d).mp hd
    exact Finset.notMem_empty _ (ho ⟨0, Nat.pos_of_ne_zero hK⟩).1

theorem omissionCount : EngineBParts.OmissionCount := by
  constructor
  · intro X G
    exact ⟨omission_mem X G, omission_pos X G, omission_card X G⟩
  · exact omission_empty

end EngineBProof412
