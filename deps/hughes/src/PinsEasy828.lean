import MajFoldPins

/-! Local proofs of the easy pins. -/

namespace ArcsFold.MajFoldPinsProbe828

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ
  ArcsFold.MajFoldPins

theorem zeroMem : ZeroMem := by
  intro L A0 Y ν hL hA0 hY
  refine ⟨le_refl 0, zero_lt_one, ?_⟩
  simp only [mul_zero, Int.fract_zero]
  have hQ : (1 : ℝ) ≤ L ^ A0 := Real.one_le_rpow hL hA0
  refine ⟨le_refl 0, zero_lt_one, 1, 0, le_refl 1, by exact_mod_cast hQ, by simp, ?_⟩
  have hpos : 0 < L ^ A0 := lt_of_lt_of_le zero_lt_one hQ
  simp [ArcsFold.Dirty.dZ]
  positivity

theorem subIco : SubIco := by
  intro L A0 Y ν θ hθ
  exact ⟨hθ.1, hθ.2.1⟩

theorem hnuDiag : HnuDiag := by
  intro k L A0 ν a b hν
  have hν' : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  unfold ArcsFold.EngineEnd.Hnu ArcsFold.Engine.cmpNu
  congr 1
  · congr 3
    push_cast
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hν']
  · simp only [sub_self, Int.cast_zero, mul_zero, Complex.exp_zero]
    rw [MeasureTheory.setIntegral_const]
    simp [MeasureTheory.measureReal_def]

theorem qMajZero : QMajZero := by
  refine ⟨?_, ?_⟩
  · intro X k L A0 ν M N ξ β
    simp [ArcsFold.EngineHead.QMaj]
  · intro X k L A0 ν M N ξ α β hi
    obtain ⟨i, hi⟩ := hi
    have : IsEmpty (ArcsFold.EngineEnd.Tup X) := ⟨fun a => by
      have h := (a i).2
      simp only [ArcsFold.Dirty.P, Finset.mem_filter] at h
      exact hi _ h.1 h.2⟩
    simp [ArcsFold.EngineHead.QMaj]

theorem malPlain : MalPlain := by
  intro M χ α t
  unfold ArcsFold.ArcsAL.Mal ArcsFold.ArcsMV.dpoly
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  dsimp only
  rw [if_pos ⟨one_dvd n, Nat.coprime_one_right _⟩]
  rw [show (((n / 1 : ℕ)) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]

theorem easyPins : ZeroMem ∧ SubIco ∧ HnuDiag ∧ QMajZero ∧ MalPlain :=
  ⟨zeroMem, subIco, hnuDiag, qMajZero, malPlain⟩

end ArcsFold.MajFoldPinsProbe828
