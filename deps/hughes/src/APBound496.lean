import APLift496

namespace APBound496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496 APLift496

set_option backward.isDefEq.respectTransparency false

lemma boxT_of_abs (T : ℝ) (z : Vec) (hz : |(z.1 : ℝ)| ≤ T ∧ |(z.2 : ℝ)| ≤ T) :
    z ∈ boxT T := by
  have h1 : z.1 ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hz.1)
  have h2 : -z.1 ≤ ⌊T⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs _).trans hz.1)
  have h3 : z.2 ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hz.2)
  have h4 : -z.2 ≤ ⌊T⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs _).trans hz.2)
  simp only [boxT, Finset.mem_product, Finset.mem_Icc]
  omega

noncomputable def extendVec {n : ℕ} (z : Fin (n+1) → Vec) (j : ℕ) : Vec :=
  z ⟨min j n,by omega⟩

noncomputable def extendStep {n : ℕ} (a : Fin n → ℕ) (j : ℕ) : ℕ :=
  if h : j < n then a ⟨j,h⟩ else 0

lemma extendVec_at {n : ℕ} (z : Fin (n+1) → Vec) (j : Fin (n+1)) :
    extendVec z j = z j := by
  unfold extendVec
  congr 1
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

lemma lift_bound (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (hR : 1 ≤ R) (hbound : PathBoundAt ν k A B T R)
    (a : Fin (2*R+1) → AState X A B)
    (haw : walkW (AAnu X k L A0 ν A B) R a ≠ 0)
    (z : Fin (2*R+1) → Vec) (hz : ∀ j, Cnu ν (z j)) (hz0 : z 0 = e1)
    (he : ∀ j, image ν (posA (a 0)) (z j) = posA (a j)) :
    ∀ j, z j ∈ boxT T := by
  have hn := walk_nonzero X k L A0 ν hν A B R hR a haw
  have hV := (lifted_tests X k ν A B hA hB R a hn.1 hband z hz he).1
  have hex (j : Fin (2*R)) : ∃ Dd aa bb : ℕ,
      env k (z j.castSucc) (z j.succ) Dd aa bb ≠ 0 ∨
      env k (z j.succ) (z j.castSucc) Dd aa bb ≠ 0 := by
    have hf := (Finset.prod_ne_zero_iff.mp haw) j (Finset.mem_univ j)
    change (if (j : ℕ)%2=0 then _ else _) ≠ 0 at hf
    by_cases hj : (j : ℕ)%2=0
    · rw [if_pos hj,lift_entry X k L A0 ν hν hk A B hA hband R a hn.1 z he
        j.castSucc j.succ (hn.2.1 j)] at hf
      exact ⟨_,_,_,Or.inl (step_env X k _ _ _ _ hf)⟩
    · rw [if_neg hj,lift_entry X k L A0 ν hν hk A B hA hband R a hn.1 z he
        j.succ j.castSucc ((joined_symm X _ _).mp (hn.2.1 j))] at hf
      have hs : stepW X k (z j.succ) (z j.castSucc) (grpA (a j.succ)) (grpA (a j.castSucc)) ≠ 0 :=
        by simpa using hf
      exact ⟨_,_,_,Or.inr (step_env X k _ _ _ _ hs)⟩
  choose Dd aa bb henv using hex
  have hr := root_ranges A B hA (posA (a 0)) (a 0).1.1.2
  have hb := hbound (((posA (a 0)).1 : ℝ)/A) (((posA (a 0)).2 : ℝ)/B)
    ((cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) (2*R) (extendVec z)
    (extendStep Dd) (extendStep aa) (extendStep bb) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    (by omega) le_rfl (by simpa [extendVec] using hz0)
  have hfirst : ∀ n ≤ 2*R,
      A ≤ (gEr ν A B (((posA (a 0)).1 : ℝ)/A) (((posA (a 0)).2 : ℝ)/B)
        ((cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) (extendVec z n)).1 ∧
      (gEr ν A B (((posA (a 0)).1 : ℝ)/A) (((posA (a 0)).2 : ℝ)/B)
        ((cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) (extendVec z n)).1 ≤ 16*A := by
    intro n hn'
    have hv := (hV ⟨n,by omega⟩).1
    simpa only [extendVec, Nat.min_eq_left hn'] using ⟨hv.1,hv.2.1⟩
  have hsteps : ∀ n < 2*R,
      env k (extendVec z n) (extendVec z (n+1)) (extendStep Dd n) (extendStep aa n) (extendStep bb n) ≠ 0 ∨
      env k (extendVec z (n+1)) (extendVec z n) (extendStep Dd n) (extendStep aa n) (extendStep bb n) ≠ 0 := by
    intro n hn'
    simpa [extendVec, extendStep, hn', Nat.min_eq_left (Nat.le_of_lt hn'),
      Nat.min_eq_left (Nat.succ_le_of_lt hn'),Fin.castSucc_mk,Fin.succ_mk] using henv ⟨n,hn'⟩
  have hbounds := hb hfirst hsteps
  intro j
  apply boxT_of_abs T
  simpa only [extendVec_at z j] using hbounds j (by omega)

end APBound496
