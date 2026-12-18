import RootPathBound479

namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- All guards and the support factor of a nonzero envelope. -/
theorem env_support (k : Kern) (z w : Vec) (D a b : ℕ)
    (h : env k z w D a b ≠ 0) :
    D ≠ 0 ∧ k.d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * k.d0 ∧
      (D : ℤ) ∣ det z w ∧ k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
  have hD : D ≠ 0 := by
    intro he
    subst D
    simp [env] at h
  have hdvd : (D : ℤ) ∣ det z w := by
    by_contra hn
    simp [env, hn] at h
  have hwin : k.d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * k.d0 := by
    by_contra hn
    simp [env, hdvd, hn] at h
  have hpsi : k.ψ1 (((det z w / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
    intro he
    simp only [env, ite_eq_left hdvd, he, mul_zero, ne_eq, not_true_eq_false] at h
  exact ⟨hD, hwin.1, hwin.2, hdvd, hpsi⟩

/-- Support bounds including the scale forced by the first edge. -/
theorem env_det_bound (k : Kern) (T0 : ℝ) (z w : Vec) (D a b : ℕ)
    (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (hY : 1 ≤ k.Y)
    (h : env k z w D a b ≠ 0) :
    (1 / 2 : ℝ) < k.d0 ∧
      |(det z w : ℝ)| ≤ 2 * k.d0 * k.Y * max T0 0 := by
  obtain ⟨hD, hwinlo, hwinhi, hdvd, hpsi⟩ := env_support k z w D a b h
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD
  have hd0 : (1 / 2 : ℝ) < k.d0 := by linarith
  refine ⟨hd0, ?_⟩
  have hYpos : 0 < k.Y := by linarith
  have hq : |(((det z w / D : ℤ) : ℝ) / k.Y)| ≤ T0 := by
    by_contra hn
    exact hpsi (hsupp _ (lt_of_not_ge hn))
  have hq' : |((det z w / D : ℤ) : ℝ)| ≤ max T0 0 * k.Y := by
    rw [abs_div, abs_of_pos hYpos] at hq
    exact (div_le_iff₀ hYpos).mp (hq.trans (le_max_left _ _))
  have hid : (det z w : ℝ) = (D : ℝ) * ((det z w / D : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
  rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
  calc
    (D : ℝ) * |((det z w / D : ℤ) : ℝ)| ≤ D * (max T0 0 * k.Y) :=
      mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg D)
    _ ≤ (2 * k.d0) * (max T0 0 * k.Y) :=
      mul_le_mul_of_nonneg_right hwinhi.le (mul_nonneg (le_max_right _ _) hYpos.le)
    _ = 2 * k.d0 * k.Y * max T0 0 := by ring

/-- The reversed envelope requires no symmetry assumption on psi. -/
theorem edge_det_bound (k : Kern) (T0 : ℝ) (z w : Vec) (D a b : ℕ)
    (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (hY : 1 ≤ k.Y)
    (h : env k z w D a b ≠ 0 ∨ env k w z D a b ≠ 0) :
    (1 / 2 : ℝ) < k.d0 ∧
      |(det z w : ℝ)| ≤ 2 * k.d0 * k.Y * max T0 0 := by
  rcases h with h | h
  · exact env_det_bound k T0 z w D a b hsupp hY h
  · obtain ⟨hd, hb⟩ := env_det_bound k T0 w z D a b hsupp hY h
    refine ⟨hd, ?_⟩
    have he : det z w = -det w z := by unfold det; ring
    simpa only [he, Int.cast_neg, abs_neg] using hb

end PathProof483
