import BoxDefs

namespace Box

theorem dz_of_round (x : ℝ) (n : ℤ)
    (hlo : (n : ℝ) - 1 / 2 ≤ x) (hhi : x < (n : ℝ) + 1 / 2) :
    Dirty.dZ x = |x - (n : ℝ)| := by
  unfold Dirty.dZ
  rw [round_eq_iff.mpr ⟨hlo, hhi⟩]

theorem strip_pins (X : Dirty.Data) (zStar : X.Zz.Pos)
    (hz : zStar.val = Count.e1) (hp : X.Zz.points = fixturePoints) :
    InStrip X zStar 2 1024 1 Count.e1 ∧
    InStrip X zStar 2 1024 1 (1, 2) ∧
    ¬ InStrip X zStar 3 1024 1 (1, 2) ∧
    ¬ InStrip X zStar 2 1024 0 (1, 2) ∧
    ¬ InStrip X zStar 2 1024 1 (1, 4) := by
  norm_num [InStrip, hz, hp, fixturePoints, Count.det, Count.e1]

theorem defsPins : DefsPins := by
  have h15 : Dirty.dZ ((1 : ℝ) / 5) = (1 : ℝ) / 5 := by
    rw [dz_of_round _ 0 (by norm_num) (by norm_num)]
    norm_num
  have h35 : Dirty.dZ ((3 : ℝ) / 5) = (2 : ℝ) / 5 := by
    rw [dz_of_round _ 1 (by norm_num) (by norm_num)]
    norm_num
  have h1 : Dirty.dZ (5 * ((1 : ℝ) / 5)) = 0 := by
    norm_num [Dirty.dZ]
  unfold DefsPins
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, h35, h1, ?_, strip_pins⟩
  · norm_num [latticePoint]
  · norm_num [latticeLength, latticePoint]
  · norm_num [latticeLength, latticePoint, Real.sqrt_div]
  · norm_num [boxConstant]
  · norm_num [boxConstant]
  · norm_num [fixtureMatrix, Matrix.det_fin_two]
  · norm_num [act, fixtureMatrix, Count.e1]
  · norm_num [act, fixtureMatrix]
  · norm_num [Count.det]
  · norm_num [act, fixtureMatrix, Count.det]
  · norm_num [fixturePoints, Count.e1]

end Box
