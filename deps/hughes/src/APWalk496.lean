import APGood496
import RootAltPath479

namespace APWalk496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def walkW (M : Matrix ι ι ℂ) (R : ℕ) (a : Fin (2*R+1) → ι) : ℂ :=
  ∏ j : Fin (2*R), if (j : ℕ)%2=0 then M (a j.castSucc) (a j.succ)
    else star (M (a j.succ) (a j.castSucc))

noncomputable def walks (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) :
    Finset (Fin (2*R+1) → ι) := Finset.univ.filter (fun a => a (Fin.last (2*R)) = a 0)

lemma trace_walks (hAlt : AltPath) (M : Matrix ι ι ℂ) (R : ℕ) :
    (∑ x, ((M * Mᴴ)^R) x x) = ∑ a ∈ walks ι R, walkW M R a := by
  have he (x : ι) := hAlt ι M R x x
  simp_rw [he, Finset.sum_filter]
  change (∑ x, ∑ a : Fin (2*R+1) → ι,
    if a 0 = x ∧ a (Fin.last (2*R)) = x then walkW M R a else 0) = _
  rw [Finset.sum_comm]
  unfold walks
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (a 0)]
  · simp
  · intro x hx hne
    simp [Ne.symm hne]
  · simp

lemma arithmetic_walks (hAlt : AltPath) (X : Data) (k : Kern) (L A0 : ℝ)
    (ν : ℤ) (A B : ℝ) (R : ℕ) :
    momentA X k L A0 ν A B R = ((C (setup X)^2 : ℝ) : ℂ) *
      ∑ a ∈ walks (AState X A B) R, walkW (AAnu X k L A0 ν A B) R a := by
  unfold momentA
  rw [trace_walks hAlt]

lemma AAnu_entry (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ)
    (x y : AState X A B)
    (hg : GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y))
    (hj : JoinedG X (grpA x) (grpA y)) :
    AAnu X k L A0 ν A B x y = (edgeC X : ℂ) *
      PsiNu k L A0 ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
        (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y)) := by
  simp only [AAnu, if_pos hg, KK, kNuRaw, kNuComp, if_pos hj, PsiNu, mul_sub]

lemma AAnu_nonzero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ)
    (hν : ν ≠ 0) (A B : ℝ) (x y : AState X A B)
    (h : AAnu X k L A0 ν A B x y ≠ 0) :
    GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) ∧
      JoinedG X (grpA x) (grpA y) ∧ ν ∣ Count.det (posA x) (posA y) := by
  have hg : GoodA X k ν (posA x) (grpA x) ∧ GoodA X k ν (posA y) (grpA y) := by
    by_contra hn
    exact h (by simp [AAnu, hn])
  have hj : JoinedG X (grpA x) (grpA y) := by
    by_contra hn
    exact h (by simp [AAnu, hg, KK, kNuRaw, kNuComp, hn])
  refine ⟨hg.1,hg.2,hj,?_⟩
  by_contra hd
  have hz := (APKernel496.vanish L A0 k ν hν
    (APMeasure496.measurableSet_M1nu L A0 k.Y ν) (posA x) (posA y) (DprodG X (grpA x) (grpA y))
    (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y)) hd).2.2
  exact h (by rw [AAnu_entry X k L A0 ν A B x y hg hj, hz, mul_zero])

lemma walk_nonzero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (A B : ℝ) (R : ℕ) (hR : 1 ≤ R) (a : Fin (2*R+1) → AState X A B)
    (h : walkW (AAnu X k L A0 ν A B) R a ≠ 0) :
    (∀ j, GoodA X k ν (posA (a j)) (grpA (a j))) ∧
    (∀ j : Fin (2*R), JoinedG X (grpA (a j.castSucc)) (grpA (a j.succ))) ∧
    (∀ j : Fin (2*R), ν ∣ Count.det (posA (a j.castSucc)) (posA (a j.succ))) := by
  have hf (j : Fin (2*R)) :
      (GoodA X k ν (posA (a j.castSucc)) (grpA (a j.castSucc)) ∧
       GoodA X k ν (posA (a j.succ)) (grpA (a j.succ))) ∧
      JoinedG X (grpA (a j.castSucc)) (grpA (a j.succ)) ∧
      ν ∣ Count.det (posA (a j.castSucc)) (posA (a j.succ)) := by
    have hj := (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)
    change (if (j : ℕ)%2=0 then _ else _) ≠ 0 at hj
    by_cases hp : (j : ℕ)%2=0
    · rw [if_pos hp] at hj
      have hh := AAnu_nonzero X k L A0 ν hν A B _ _ hj
      exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2.1,hh.2.2.2⟩
    · rw [if_neg hp] at hj
      have hh := AAnu_nonzero X k L A0 ν hν A B _ _ (by simpa using hj)
      exact ⟨⟨hh.2.1,hh.1⟩,(APBase496.joined_symm X _ _).mp hh.2.2.1,
        (APBase496.det_swap ν _ _).mp hh.2.2.2⟩
  refine ⟨?_,fun j => (hf j).2.1,fun j => (hf j).2.2⟩
  intro j
  by_cases hj : (j : ℕ) < 2*R
  · let e : Fin (2*R) := ⟨j,hj⟩
    have he : e.castSucc = j := Fin.ext rfl
    simpa [he] using (hf e).1.1
  · let e : Fin (2*R) := ⟨2*R-1,by omega⟩
    have he : e.succ = j := by apply Fin.ext; dsimp [e]; omega
    simpa [he] using (hf e).1.2

end APWalk496
