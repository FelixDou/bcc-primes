import CleanPieces

namespace P2
open Reg Clean

abbrev Shared (D : Setup) := {H : Finset D.S // IsShared D H}
noncomputable instance sharedFintype (D : Setup) : Fintype (Shared D) := Fintype.ofFinite _
abbrev Inc (D : Setup) (s : State D) := {H : Shared D // H.1 ⊆ grp s}

noncomputable def fiberMap (D : Setup) (s : State D) (H : Inc D s) :
    ∀ i : Fin D.K, ((grp s).filter (fun p => D.band p = i)).powersetCard D.J :=
  fun i => ⟨H.1.1.filter (fun p => D.band p = i), by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset_filter _ H.2, H.1.2 i⟩⟩

theorem fiberMap_injective (D : Setup) (s : State D) :
    Function.Injective (fiberMap D s) := by
  intro H H' he
  apply Subtype.ext
  apply Subtype.ext
  ext p
  have h := congrArg (fun f => (f (D.band p)).1) he
  have hh := Finset.ext_iff.mp h p
  simpa [fiberMap] using hh

theorem card_inc_le (D : Setup) (s : State D) :
    Fintype.card (Inc D s) ≤ (D.J + 1) ^ D.K := by
  classical
  calc
    Fintype.card (Inc D s) ≤ Fintype.card
        (∀ i : Fin D.K, ((grp s).filter (fun p => D.band p = i)).powersetCard D.J) :=
      Fintype.card_le_of_injective _ (fiberMap_injective D s)
    _ = (D.J + 1) ^ D.K := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe, Finset.card_powersetCard]
      have hg (i : Fin D.K) : ((grp s).filter (fun p => D.band p = i)).card = D.J + 1 := s.2 i
      simp [hg, Nat.choose_succ_self_right]

end P2
