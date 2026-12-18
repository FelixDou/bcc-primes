import StateMoment484

namespace ModelPath484
open Classical Reg Count Dirty Engine Matrix RootDecomp479
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma altWt_relation (M : Matrix ι ι ℂ) (rel : ι → ι → Prop)
    (hs : ∀ x y, rel x y ↔ rel y x) (n : ℕ) (p : Fin (n+1) → ι) :
    altWt (fun x y => if rel x y then M x y else 0) n p =
      if ∀ j : Fin n, rel (p j.castSucc) (p j.succ) then altWt M n p else 0 := by
  have hf (j : Fin n) :
      (if (j : ℕ) % 2 = 0 then
          (if rel (p j.castSucc) (p j.succ) then M (p j.castSucc) (p j.succ) else 0)
        else star (if rel (p j.succ) (p j.castSucc) then M (p j.succ) (p j.castSucc) else 0)) =
      if rel (p j.castSucc) (p j.succ) then
        (if (j : ℕ) % 2 = 0 then M (p j.castSucc) (p j.succ)
        else star (M (p j.succ) (p j.castSucc))) else 0 := by
    by_cases hj : (j : ℕ)%2 = 0 <;>
      by_cases he : rel (p j.castSucc) (p j.succ) <;>
        simp [hj, he, ← hs (p j.castSucc) (p j.succ)]
  unfold altWt
  simp_rw [hf]
  by_cases h : ∀ j : Fin n, rel (p j.castSucc) (p j.succ)
  · simp [h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

variable (D : Setup)

noncomputable def rawMatrix (κ : State D → State D → ℂ) : Matrix (State D) (State D) ℂ :=
  fun s t => ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ)+1))⁻¹ : ℝ) : ℂ) * κ s t

lemma altWt_AAAof (good : State D → Prop) (κ : State D → State D → ℂ)
    (n : ℕ) (hn : 1 ≤ n) (p : Fin (n+1) → State D) :
    altWt (AAAof D good κ) n p =
      if (∀ j : Fin n, Joined D (p j.castSucc) (p j.succ)) ∧ (∀ j, good (p j)) then
        altWt (rawMatrix D κ) n p else 0 := by
  have hM : AAAof D good κ =
      gate (fun s t => if Joined D s t then rawMatrix D κ s t else 0) good := by
    ext s t
    by_cases hj : Joined D s t <;> by_cases hs : good s <;> by_cases ht : good t <;>
      simp [AAAof, gate, rawMatrix, hj, hs, ht]
  rw [hM]
  rw [altWt_gate (ι := State D)
    (fun s t => if Joined D s t then rawMatrix D κ s t else 0) good n hn p]
  rw [altWt_relation (rawMatrix D κ) (Joined D)
    (fun s t => by simp [Reg.Joined, Finset.inter_comm]) n p]
  split_ifs <;> simp_all

noncomputable def supportedPaths (good : State D → Prop) (R : ℕ) (x : State D) :
    Finset (Fin (2*R+1) → State D) :=
  (statePaths D R x).filter (fun p =>
    coherent D (fun j => grp (p j)) (fun j => pos (p j)) ∧
      (∀ j : Fin (2*R), Joined D (p j.castSucc) (p j.succ)) ∧ ∀ j, good (p j))

lemma moment_supported_paths (hAlt : AltPath) (good : State D → Prop)
    (κ : State D → State D → ℂ) (R : ℕ) (hR : 1 ≤ R) (x : State D) (hx : pos x = D.root) :
    momentG D (AAAof D good κ) R (grp x) = ((C D ^ 2 : ℝ) : ℂ) *
      ∑ p ∈ supportedPaths D good R x,
        altWt (rawMatrix D κ) (2*R) p *
          ∏ q ∈ used D (fun j => grp (p j)), (n D q : ℂ)⁻¹ := by
  rw [moment_state_paths D hAlt _ R hR x hx]
  congr 1
  unfold supportedPaths
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [altWt_AAAof D good κ (2*R) (by omega)]
  split_ifs <;> simp_all

end ModelPath484
