import BoxB1Algebra

namespace BoxPieces

theorem base_det (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) :
    (baseMatrix X zStar D).det = -(D : ℤ) := by
  have hw : Count.det zStar.val (Count.w_z X.W zStar) = 1 := X.W.det_one zStar
  calc
    (baseMatrix X zStar D).det = -(D : ℤ) * Count.det zStar.val (Count.w_z X.W zStar) := by
      simp only [baseMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Count.det]
      ring
    _ = -(D : ℤ) := by rw [hw, mul_one]

theorem tau_ne_zero (X : Dirty.Data) (zStar : X.Zz.Pos) :
    Count.tau X.ρ zStar.val ≠ 0 := by
  intro h
  have hb := (X.Zz.ratio_bounds zStar.val zStar.property zStar.val zStar.property).1
  rw [h, zero_div] at hb
  norm_num at hb

theorem coordinates (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (z : Count.Vec)
    (hdiv : (D : ℤ) ∣ Count.det zStar.val z) :
    z = Box.act (baseMatrix X zStar D)
      (Count.det zStar.val z / (D : ℤ), Count.det z (Count.w_z X.W zStar)) := by
  have hw : Count.det zStar.val (Count.w_z X.W zStar) = 1 := X.W.det_one zStar
  have hj := Int.ediv_mul_cancel hdiv
  apply Prod.ext
  · change z.1 = (D : ℤ) * (Count.w_z X.W zStar).1 *
        (Count.det zStar.val z / (D : ℤ)) + zStar.val.1 * Count.det z (Count.w_z X.W zStar)
    calc
      z.1 = Count.det zStar.val (Count.w_z X.W zStar) * z.1 := by rw [hw, one_mul]
      _ = Count.det zStar.val z * (Count.w_z X.W zStar).1 +
          zStar.val.1 * Count.det z (Count.w_z X.W zStar) := by unfold Count.det; ring
      _ = _ := by
        conv_lhs => rw [← hj]
        ring
  · change z.2 = (D : ℤ) * (Count.w_z X.W zStar).2 *
        (Count.det zStar.val z / (D : ℤ)) + zStar.val.2 * Count.det z (Count.w_z X.W zStar)
    calc
      z.2 = Count.det zStar.val (Count.w_z X.W zStar) * z.2 := by rw [hw, one_mul]
      _ = Count.det zStar.val z * (Count.w_z X.W zStar).2 +
          zStar.val.2 * Count.det z (Count.w_z X.W zStar) := by unfold Count.det; ring
      _ = _ := by
        conv_lhs => rw [← hj]
        ring

theorem tau_act (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (u : Count.Vec) :
    Count.tau X.ρ (Box.act (baseMatrix X zStar D) u) =
      (u.2 : ℝ) * Count.tau X.ρ zStar.val +
      (u.1 : ℝ) * (D : ℝ) * Count.tau X.ρ (Count.w_z X.W zStar) := by
  simp only [Count.tau, Box.act, baseMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

theorem stripTransport : StripTransport := by
  refine ⟨base_det, ?_⟩
  intro X zStar D Y Ct hY z hz
  let u : Count.Vec := (Count.det zStar.val z / (D : ℤ), Count.det z (Count.w_z X.W zStar))
  have hcoord : z = Box.act (baseMatrix X zStar D) u := coordinates X zStar D z hz.2.1
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hratio : (Box.latticePoint Y (Box.alpha X zStar D) u).2 =
      Count.tau X.ρ z / Count.tau X.ρ zStar.val := by
    change (u.2 : ℝ) + (u.1 : ℝ) * ((D : ℝ) *
      (Count.tau X.ρ (Count.w_z X.W zStar) / Count.tau X.ρ zStar.val)) = _
    conv_rhs => rw [hcoord, tau_act]
    field_simp [tau_ne_zero X zStar]
  refine ⟨u, hcoord, ?_, ?_, ?_⟩
  · change |((Count.det zStar.val z / (D : ℤ) : ℤ) : ℝ) / Y| ≤ Ct
    rw [abs_div, abs_of_pos hYp]
    exact (div_le_iff₀ hYp).2 hz.2.2
  · rw [hratio]
    exact (X.Zz.ratio_bounds zStar.val zStar.property z hz.1).1
  · rw [hratio]
    exact (X.Zz.ratio_bounds zStar.val zStar.property z hz.1).2

end BoxPieces
