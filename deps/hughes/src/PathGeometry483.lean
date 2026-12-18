import RootPathBound479

namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- Use the scaled strip [1,16] to avoid losses from bounding s twice. -/
theorem scaled_strip (ν : ℤ) (A B s t r : ℝ) (z : Vec) (hA : 0 < A)
    (h : A ≤ (gEr ν A B s t r z).1 ∧ (gEr ν A B s t r z).1 ≤ 16 * A) :
    1 ≤ s * tau ((ν : ℝ) * r) z ∧ s * tau ((ν : ℝ) * r) z ≤ 16 := by
  change A ≤ A * s * tau ((ν : ℝ) * r) z ∧
    A * s * tau ((ν : ℝ) * r) z ≤ 16 * A at h
  constructor <;> nlinarith [h.1, h.2]

/-- Exact slope identity, including both signs of the determinant. -/
theorem slope_identity (ρ s : ℝ) (z w : Vec)
    (hz : s * tau ρ z ≠ 0) (hw : s * tau ρ w ≠ 0) :
    (w.2 : ℝ) / (s * tau ρ w) - (z.2 : ℝ) / (s * tau ρ z) =
      s * (det z w : ℝ) / ((s * tau ρ z) * (s * tau ρ w)) := by
  have hs0 : s ≠ 0 := (mul_ne_zero_iff.mp hz).1
  have htz : tau ρ z ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have htw : tau ρ w ≠ 0 := (mul_ne_zero_iff.mp hw).2
  field_simp [hs0, htz, htw]
  unfold tau det
  push_cast
  ring

/-- A single slope increment is bounded in the scaled strip. -/
theorem slope_increment (ρ s L : ℝ) (z w : Vec) (hs : 0 ≤ s)
    (hz : 1 ≤ s * tau ρ z) (hw : 1 ≤ s * tau ρ w)
    (hd : |(det z w : ℝ)| ≤ L) :
    |(w.2 : ℝ) / (s * tau ρ w) - (z.2 : ℝ) / (s * tau ρ z)| ≤ s * L := by
  have hpz : 0 < s * tau ρ z := by linarith
  have hpw : 0 < s * tau ρ w := by linarith
  have hden : 1 ≤ (s * tau ρ z) * (s * tau ρ w) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)]
  rw [slope_identity ρ s z w (ne_of_gt hpz) (ne_of_gt hpw), abs_div,
    abs_mul s, abs_of_nonneg hs, abs_of_pos (mul_pos hpz hpw)]
  have hnum : 0 ≤ s * |(det z w : ℝ)| := mul_nonneg hs (abs_nonneg _)
  calc
    s * |(det z w : ℝ)| / ((s * tau ρ z) * (s * tau ρ w)) ≤
        s * |(det z w : ℝ)| := div_le_self hnum hden
    _ ≤ s * L := mul_le_mul_of_nonneg_left hd hs

/-- Finite summation by induction, starting at a zero slope. -/
theorem slope_sum (f : ℕ → ℝ) (H : ℝ) (n : ℕ) (h0 : f 0 = 0)
    (hd : ∀ j < n, |f (j + 1) - f j| ≤ H) :
    ∀ j ≤ n, |f j| ≤ (j : ℝ) * H := by
  intro j hj
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    have hjn : j < n := by omega
    have hprev := ih (by omega)
    calc
      |f (j + 1)| = |(f (j + 1) - f j) + f j| := by congr 1; ring
      _ ≤ |f (j + 1) - f j| + |f j| := abs_add_le _ _
      _ ≤ H + (j : ℝ) * H := add_le_add (hd j hjn) hprev
      _ = ((j + 1 : ℕ) : ℝ) * H := by push_cast; ring

end PathProof483

namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- The coordinate bound at every vertex, for an arbitrary real determinant bound. -/
theorem vertical_bound (ρ s L : ℝ) (n R : ℕ) (z : ℕ → Vec)
    (hs : 1 ≤ s) (hs16 : s ≤ 16) (hL : 0 ≤ L) (hn : n ≤ 2 * R)
    (h0 : z 0 = e1)
    (ht : ∀ j ≤ n, 1 ≤ s * tau ρ (z j) ∧ s * tau ρ (z j) ≤ 16)
    (hd : ∀ j < n, |(det (z j) (z (j + 1)) : ℝ)| ≤ L) :
    ∀ j ≤ n, |((z j).2 : ℝ)| ≤ 512 * (R : ℝ) * L := by
  have hs0 : 0 ≤ s := by linarith
  have hf0 : ((z 0).2 : ℝ) / (s * tau ρ (z 0)) = 0 := by simp [h0, e1]
  have hf := slope_sum (fun j => ((z j).2 : ℝ) / (s * tau ρ (z j)))
    (s * L) n hf0 (by
      intro j hj
      exact slope_increment ρ s L (z j) (z (j + 1)) hs0
        (ht j (by omega)).1 (ht (j + 1) (by omega)).1 (hd j hj))
  intro j hj
  have htpos : 0 < s * tau ρ (z j) := lt_of_lt_of_le zero_lt_one (ht j hj).1
  have hcast : (j : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hj.trans hn
  have hsL : s * L ≤ 16 * L := mul_le_mul_of_nonneg_right hs16 hL
  calc
    |((z j).2 : ℝ)| = |((z j).2 : ℝ) / (s * tau ρ (z j))| * (s * tau ρ (z j)) := by
      rw [abs_div, abs_of_pos htpos, div_mul_cancel₀ _ (ne_of_gt htpos)]
    _ ≤ ((j : ℝ) * (s * L)) * 16 :=
      mul_le_mul (hf j hj) (ht j hj).2 htpos.le
        (mul_nonneg (Nat.cast_nonneg j) (mul_nonneg hs0 hL))
    _ ≤ ((2 * (R : ℝ)) * (16 * L)) * 16 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact mul_le_mul hcast hsL (mul_nonneg hs0 hL) (by positivity)
    _ = 512 * (R : ℝ) * L := by ring

end PathProof483
