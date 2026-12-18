import RootZ

namespace RootZGeometry
open Classical
open Reg Count Dirty Engine EngineRoot

/-- The positive horizontal scale suffices for the ratio bounds. -/
theorem scaled_tau_bounds (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A)
    (z : Vec) (hz : z ∈ Zset ν A B T s t0 r) :
    1 ≤ s * tau ((ν : ℝ) * r) z ∧ s * tau ((ν : ℝ) * r) z ≤ 16 := by
  have h := (Finset.mem_filter.mp hz).2
  have hl : A * 1 ≤ A * (s * tau ((ν : ℝ) * r) z) := by
    simpa only [gEr, mul_one, mul_assoc] using h.2.1
  have hu : A * (s * tau ((ν : ℝ) * r) z) ≤ A * 16 := by
    simpa only [gEr, mul_assoc, mul_comm A 16] using h.2.2.1
  exact ⟨(mul_le_mul_iff_right₀ hA).mp hl, (mul_le_mul_iff_right₀ hA).mp hu⟩

theorem primitive_mem (ν : ℤ) (A B T s t0 r : ℝ) (z : Vec)
    (hz : z ∈ Zset ν A B T s t0 r) : Primitive z :=
  (Finset.mem_filter.mp hz).2.1.1

theorem root_mem (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hT : 1 ≤ T) (hs : 1 ≤ s) (hsu : s ≤ 16) (ht : 1 ≤ t0) (htu : t0 ≤ 2) :
    e1 ∈ Zset ν A B T s t0 r := by
  have hf : (1 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simpa using hT)
  have hAz : A ≤ A * s := by nlinarith
  have hAu : A * s ≤ 16 * A := by nlinarith
  have hBz : B ≤ B * t0 := by nlinarith
  have hBu : B * t0 ≤ 2 * B := by nlinarith
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨by dsimp [e1]; omega, hf⟩
    · exact Finset.mem_Icc.mpr ⟨by dsimp [e1]; omega, by dsimp [e1]; omega⟩
  · simpa [Cnu, Primitive, e1, gEr, tau] using And.intro hAz (And.intro hAu (And.intro hBz hBu))

theorem ratio_bounds (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A) (hs : 0 < s)
    (z : Vec) (hz : z ∈ Zset ν A B T s t0 r)
    (z' : Vec) (hz' : z' ∈ Zset ν A B T s t0 r) :
    (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
    tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16 := by
  obtain ⟨hl, hu⟩ := scaled_tau_bounds ν A B T s t0 r hA z hz
  obtain ⟨hl', hu'⟩ := scaled_tau_bounds ν A B T s t0 r hA z' hz'
  have hp : 0 < tau ((ν : ℝ) * r) z := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hn)
    linarith
  have hab : tau ((ν : ℝ) * r) z ≤ 16 * tau ((ν : ℝ) * r) z' := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith
  have hba : tau ((ν : ℝ) * r) z' ≤ 16 * tau ((ν : ℝ) * r) z := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr hba⟩

/-- A fixed Bezout completion works for every primitive integer vector. -/
def bezoutCompanion (z : Vec) : Vec := (-Int.gcdB z.1 z.2, Int.gcdA z.1 z.2)

theorem bezout_det (z : Vec) (hz : Primitive z) : det z (bezoutCompanion z) = 1 := by
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  simpa [det, bezoutCompanion, sub_neg_eq_add] using h.symm

theorem exists_root_data (ν : ℤ) (A B T s t0 r : ℝ)
    (he : e1 ∈ Zset ν A B T s t0 r)
    (hp : ∀ z ∈ Zset ν A B T s t0 r, Primitive z)
    (hr : ∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
      tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16)
    (X : Data) : ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr := by
  let P : PositionSet ((ν : ℝ) * r) := ⟨Zset ν A B T s t0 r, hp, he, hr⟩
  let W : CompanionChoice P :=
    ⟨fun z => bezoutCompanion z.val, fun z => bezout_det z.val (hp z.val z.property)⟩
  exact ⟨⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, P, W⟩, P, W, rfl, rfl⟩

end RootZGeometry
