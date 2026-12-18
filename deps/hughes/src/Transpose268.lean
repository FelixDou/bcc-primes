import Count268
namespace Dirty.P268
open Reg Count
noncomputable section

theorem common_eq_of_omitted {α : Type*} [DecidableEq α] (S1 S2 T : Finset α)
    (h : T \ S1 = T \ S2) : S1 ∩ T = S2 ∩ T := by
  ext p
  have hh := Finset.ext_iff.1 h p
  simp only [Finset.mem_sdiff, Finset.mem_inter] at hh ⊢
  tauto

theorem raw_det_const (X : Data) (k : Kern) (s1 s2 t : State (setup X))
    (h1 : kRaw X k s1 t ≠ 0) (h2 : kRaw X k s2 t ≠ 0)
    (ho : grp t \ grp s1 = grp t \ grp s2)
    (ha : grp s1 \ grp t = grp s2 \ grp t) :
    det (pos t).1 (pos s1).1 = det (pos t).1 (pos s2).1 := by
  have hd : Dprod X s1 t = Dprod X s2 t := by
    unfold Dprod
    rw [common_eq_of_omitted _ _ _ ho]
  have hao : aprod X s1 t = aprod X s2 t := by unfold aprod; rw [ho]
  have hba : bprod X s1 t = bprod X s2 t := by unfold bprod; rw [ha]
  have e1 := raw_det k (pos s1).1 (pos t).1 _ _ _ h1
  have e2 := raw_det k (pos s2).1 (pos t).1 _ _ _ h2
  rw [hd, hao, hba] at e1
  rw [det_antisymm (pos t).1 (pos s1).1, det_antisymm (pos t).1 (pos s2).1, e1, e2]

theorem raw_flip_det_const (X : Data) (k : Kern) (s1 s2 t : State (setup X))
    (h1 : kRaw X k t s1 ≠ 0) (h2 : kRaw X k t s2 ≠ 0)
    (ho : grp t \ grp s1 = grp t \ grp s2)
    (ha : grp s1 \ grp t = grp s2 \ grp t) :
    det (pos t).1 (pos s1).1 = det (pos t).1 (pos s2).1 := by
  have hd : Dprod X t s1 = Dprod X t s2 := by
    unfold Dprod
    rw [Finset.inter_comm (grp t) (grp s1), Finset.inter_comm (grp t) (grp s2),
      common_eq_of_omitted _ _ _ ho]
  have hao : aprod X t s1 = aprod X t s2 := by unfold aprod; rw [ha]
  have hba : bprod X t s1 = bprod X t s2 := by unfold bprod; rw [ho]
  have e1 := raw_det k (pos t).1 (pos s1).1 _ _ _ h1
  have e2 := raw_det k (pos t).1 (pos s2).1 _ _ _ h2
  rw [hd, hao, hba] at e1
  exact e1.trans e2.symm

theorem AAA_flip (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (s t : State D) : AAAof D good κ s t = AAAof D good (fun a b => κ b a) t s := by
  classical
  unfold AAAof
  have hj : Joined D s t ↔ Joined D t s := ⟨joined_symm D s t, joined_symm D t s⟩
  have hc : (Joined D s t ∧ good s ∧ good t) ↔ (Joined D t s ∧ good t ∧ good s) := by
    rw [hj]; tauto
  simp only [hc]

theorem MSI_flip (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (q t : Quad D) :
    MSI D (AAAof D good κ) St I q t =
      MSI D (AAAof D good (fun a b => κ b a)) I St t q := by
  classical
  unfold MSI
  rw [AAA_flip D good κ q.1.1 t.1.1]
  have hout : (∏ p ∈ (grp q.1.1 ∪ grp t.1.1)ᶜ, if q.1.2 p = t.1.2 p then (1 : ℂ) else 0) =
      ∏ p ∈ (grp t.1.1 ∪ grp q.1.1)ᶜ, if t.1.2 p = q.1.2 p then (1 : ℂ) else 0 := by
    rw [Finset.union_comm]
    apply Finset.prod_congr rfl
    intro p _
    simp only [eq_comm]
  rw [hout]
  ring

theorem row_as_col (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (I : Finset (Fin D.K)) (B : ℕ) (s : QuadB D B) :
    rowW D (MB D (AAAof D good κ) ∅ I B) s =
      colW D (MB D (AAAof D good (fun a b => κ b a)) I ∅ B) s := by
  unfold rowW colW
  apply Finset.sum_congr rfl
  intro t _
  change ‖MSI D (AAAof D good κ) ∅ I s.1 t.1‖ * _ =
    ‖MSI D (AAAof D good (fun a b => κ b a)) I ∅ t.1 s.1‖ * _
  rw [MSI_flip]
end
end Dirty.P268
