import BoxB1Algebra

namespace BoxPieces

theorem det_act (B : Box.Mat) (k l : Count.Vec) :
    Count.det (Box.act B k) (Box.act B l) = B.det * Count.det k l := by
  simp only [Count.det, Box.act, Matrix.det_fin_two]
  ring

theorem detIdentity : DetIdentity := by
  intro B D eps hD hB k l
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hD)
  constructor
  · rw [det_act, hB]
  · rw [det_act, hB]
    rw [show eps * (D : ℤ) * Count.det k l =
      (eps * Count.det k l) * (D : ℤ) by ring]
    exact Int.mul_ediv_cancel _ hD0

end BoxPieces
