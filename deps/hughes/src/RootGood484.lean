import RootModelPath479

namespace ModelPath484
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479

lemma dZ_period484 (t : ℝ) (m : ℤ) : dZ (t + m) = dZ t := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma tests_period484 (X : Data) (k : Kern) (G : Finset (Site X)) (t : ℝ) (m : ℤ) :
    (Test1r X k G (t + m) ∧ Test2r X G (t + m)) ↔
      (Test1r X k G t ∧ Test2r X G t) := by
  have hn (a b : ℕ) : dZ ((a : ℝ) * b * (t + m)) = dZ ((a : ℝ) * b * t) := by
    convert dZ_period484 ((a : ℝ) * b * t) ((a : ℤ) * b * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  have hd (a b c : ℕ) : dZ (((a : ℝ) - b) * c * (t + m)) =
      dZ (((a : ℝ) - b) * c * t) := by
    convert dZ_period484 (((a : ℝ) - b) * c * t) (((a : ℤ) - b) * c * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  simp only [Test1r, Test2r, Int.cast_natCast, hn, hd]

lemma wc_det484 (z : Vec) (hz : Primitive z) : det z (wc z) = 1 := by
  dsimp [det, wc]
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  norm_num only [Nat.cast_one] at h
  simpa only [mul_neg, sub_neg_eq_add] using h.symm

lemma lift_wc484 {ρ : ℝ} (Z : PositionSet ρ) (W : CompanionChoice Z) (z : Z.Pos) :
    r_z W z = tau ρ (wc z.1) / tau ρ z.1 + (det (W.w z) (wc z.1) : ℝ) := by
  have hz := wc_det484 z.1 (Z.primitive z.1 z.2)
  have hw := W.det_one z
  have ht : tau ρ z.1 ≠ 0 := by
    intro h
    have hbounds := (Z.ratio_bounds z.1 z.2 z.1 z.2).1
    rw [h] at hbounds
    norm_num at hbounds
  have h1 : (W.w z).1 = (wc z.1).1 + det (W.w z) (wc z.1) * z.1.1 := by
    dsimp [det] at *
    linear_combination (wc z.1).1 * hw - (W.w z).1 * hz
  have h2 : (W.w z).2 = (wc z.1).2 + det (W.w z) (wc z.1) * z.1.2 := by
    dsimp [det] at *
    linear_combination (wc z.1).2 * hw - (W.w z).2 * hz
  change tau ρ (W.w z) / tau ρ z.1 = _
  apply (div_eq_iff ht).mpr
  rw [add_mul, div_mul_cancel₀ _ ht]
  dsimp [tau]
  have h1' := congrArg (fun a : ℤ => (a : ℝ)) h1
  have h2' := congrArg (fun a : ℤ => (a : ℝ)) h2
  push_cast at h1' h2'
  rw [h1', h2']
  ring

abbrev rootData484 (X : Data) (ν : ℤ) (r : ℝ) (Z : PositionSet ((ν : ℝ)*r))
    (W : CompanionChoice Z) : Data := ⟨X.K, X.J, X.band, X.w, (ν : ℝ)*r, Z, W⟩

lemma good_wc484 (X : Data) (k : Kern) (ν : ℤ) (r : ℝ)
    (Z : PositionSet ((ν : ℝ)*r)) (W : CompanionChoice Z)
    (s : State (setup (rootData484 X ν r Z W))) :
    Good (rootData484 X ν r Z W) k s ↔
      Test1r X k (grp s) (rhoR ν r (pos s).1) ∧
      Test2r X (grp s) (rhoR ν r (pos s).1) := by
  change (Test1r X k (s.1.2 : Finset (Site X)) (r_z W (s.1.1 : Z.Pos)) ∧
    Test2r X (s.1.2 : Finset (Site X)) (r_z W (s.1.1 : Z.Pos))) ↔ _
  rw [lift_wc484 Z W (s.1.1 : Z.Pos)]
  exact tests_period484 X k (s.1.2 : Finset (Site X)) (rhoR ν r (pos s).1) _

end ModelPath484
