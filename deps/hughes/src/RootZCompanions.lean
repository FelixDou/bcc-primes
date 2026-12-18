import RootZ

namespace RootZCompanions
open Reg Count Dirty Engine EngineRoot

/-- A position set excludes the totalized-division edge at every point. -/
theorem tau_ne_zero {ρ : ℝ} (P : PositionSet ρ) (z : P.Pos) : tau ρ z.val ≠ 0 := by
  intro hz
  have h := (P.ratio_bounds z.val z.property z.val z.property).1
  rw [hz] at h
  norm_num at h

/-- The two determinant-one completions differ by an integer multiple of z. -/
theorem companion_coordinates (z a b : Vec) (ha : det z a = 1) (hb : det z b = 1) :
    b.1 = a.1 + det b a * z.1 ∧ b.2 = a.2 + det b a * z.2 := by
  dsimp [det] at *
  constructor
  · linear_combination a.1 * hb - b.1 * ha
  · linear_combination a.2 * hb - b.2 * ha

/-- The sign of the shift is fixed by det(b,a). -/
theorem lift_difference {ρ : ℝ} (P : PositionSet ρ) (W W' : CompanionChoice P)
    (z : P.Pos) : r_z W' z = r_z W z + (det (W'.w z) (W.w z) : ℝ) := by
  obtain ⟨h1,h2⟩ := companion_coordinates z.val (W.w z) (W'.w z)
    (W.det_one z) (W'.det_one z)
  have h1R : ((W'.w z).1 : ℝ) = ((W.w z).1 : ℝ) +
      (det (W'.w z) (W.w z) : ℝ) * (z.val.1 : ℝ) := by exact_mod_cast h1
  have h2R : ((W'.w z).2 : ℝ) = ((W.w z).2 : ℝ) +
      (det (W'.w z) (W.w z) : ℝ) * (z.val.2 : ℝ) := by exact_mod_cast h2
  have ht : tau ρ (W'.w z) = tau ρ (W.w z) +
      (det (W'.w z) (W.w z) : ℝ) * tau ρ z.val := by
    dsimp [tau]
    rw [h1R,h2R]
    ring
  change tau ρ (W'.w z) / tau ρ z.val =
    tau ρ (W.w z) / tau ρ z.val + (det (W'.w z) (W.w z) : ℝ)
  rw [ht, add_div, mul_div_cancel_right₀ _ (tau_ne_zero P z)]

/-- The distance can be expressed using only the fractional part. -/
theorem dZ_int_period (x : ℝ) (n : ℤ) : dZ (x + (n : ℝ)) = dZ x := by
  unfold dZ
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min, Int.fract_add_intCast]

theorem dZ_int_mul_period (x : ℝ) (n m : ℤ) :
    dZ ((m : ℝ) * (x + (n : ℝ))) = dZ ((m : ℝ) * x) := by
  calc
    dZ ((m : ℝ) * (x + (n : ℝ))) = dZ ((m : ℝ) * x + ((m*n : ℤ) : ℝ)) := by
      congr 1
      push_cast
      ring
    _ = dZ ((m : ℝ) * x) := dZ_int_period _ _

/-- Goodness is invariant under integral changes of the real lift. -/
theorem tests_int_period (X : Data) (k : Kern) (G : Finset (Site X)) (x : ℝ) (n : ℤ) :
    (Test1r X k G (x + (n : ℝ)) ∧ Test2r X G (x + (n : ℝ))) ↔
    (Test1r X k G x ∧ Test2r X G x) := by
  have hnat (a b : ℕ) : dZ ((a : ℝ) * b * (x + (n : ℝ))) = dZ ((a : ℝ) * b * x) := by
    exact_mod_cast dZ_int_mul_period x n ((a : ℤ) * b)
  have hdiff (a b c : ℕ) :
      dZ (((a : ℝ) - b) * c * (x + (n : ℝ))) = dZ (((a : ℝ) - b) * c * x) := by
    exact_mod_cast dZ_int_mul_period x n (((a : ℤ) - b) * c)
  simp only [Test1r, Test2r, Int.cast_natCast, hnat, hdiff]

end RootZCompanions
