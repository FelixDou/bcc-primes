import BoxNonVacData

namespace Box

theorem nv_firstArithmetic (D ell : ℕ) (hD : D = 2 ∨ D = 3)
    (hlo : 1 ≤ ell) (hhi : (ell : ℝ) ≤ (1024 : ℝ) ^ (0.2 : ℝ)) :
    (1024 : ℝ) ^ (-0.7 : ℝ) < Dirty.dZ ((ell : ℝ) * D * ((1 : ℝ) / 10)) := by
  rw [nv_power02] at hhi
  have hell : ell ≤ 4 := by exact_mod_cast hhi
  rw [nv_powerNeg07]
  interval_cases ell <;> rcases hD with rfl | rfl <;>
    norm_num [Dirty.dZ, round_eq]

theorem nv_test1 : Dirty.Test1 nvX fixtureKern nvState := by
  intro D _ hDlo hDhi ell hlo hhi
  change (2 : ℝ) ≤ D at hDlo
  have hdlo : 2 ≤ D := by exact_mod_cast hDlo
  have hdhi : D < 4 := by
    change (D : ℝ) < 2 * 2 at hDhi
    norm_num at hDhi
    exact_mod_cast hDhi
  have hd : D = 2 ∨ D = 3 := by omega
  change (1024 : ℝ) ^ (-0.7 : ℝ) <
    Dirty.dZ ((ell : ℝ) * D * Count.r_z nvX.W nvZStar)
  rw [nv_rz]
  exact nv_firstArithmetic D ell hd hlo hhi

theorem nv_omission : Dirty.IsOmission nvX (Reg.grp nvState) 2 := by
  refine ⟨fun _ => nvQ3, ?_, ?_⟩
  · intro i
    refine ⟨Finset.mem_univ _, ?_⟩
    exact Subsingleton.elim _ _
  · change 2 = ∏ q ∈ (Finset.univ : Finset (Dirty.Site nvX)) \
        (Finset.univ : Finset (Fin 1)).image (fun _ => nvQ3), Dirty.val q
    rw [nv_sites]
    have himage : (Finset.univ : Finset (Fin 1)).image (fun _ => nvQ3) = {nvQ3} := by
      simp
    rw [himage]
    have hdiff : ({nvQ2, nvQ3} : Finset (Dirty.Site nvX)) \
        {nvQ3} = {nvQ2} := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq | hq, hn⟩
        · exact hq
        · exact (hn hq).elim
      · intro hq
        subst q
        exact ⟨Or.inl rfl, nvQ_ne⟩
    rw [hdiff]
    norm_num [nvQ2, Dirty.val]

theorem b1NonVac : B1NonVac := by
  refine ⟨nvX, nvZStar, nvState, rfl, rfl, ?_, ?_, rfl, rfl, ?_,
    rfl, rfl, rfl, nv_rz, ?_, rfl, ?_, ?_, ?_, nv_test1, nv_omission,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    rfl
  · intro z
    rfl
  · unfold alpha
    rw [nv_rz]
    norm_num
  · norm_num [fixtureKern]
  · norm_num
  · norm_num
  · norm_num [fixtureKern]
  · norm_num [fixtureKern]
  · intro ell hlo hhi
    change (1024 : ℝ) ^ (-0.7 : ℝ) <
      Dirty.dZ ((ell : ℝ) * 2 * Count.r_z nvX.W nvZStar)
    rw [nv_rz]
    exact nv_firstArithmetic 2 ell (Or.inl rfl) hlo hhi
  · norm_num [InStrip, nvX, nvZStar, nvPositions, fixturePoints, fixtureKern,
      Count.det, Count.e1]
  · norm_num [InStrip, nvX, nvZStar, nvPositions, fixturePoints, fixtureKern,
      Count.det, Count.e1]
  · norm_num [Count.e1]

end Box
