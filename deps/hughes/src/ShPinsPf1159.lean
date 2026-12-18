import ThmCofPins

/-! Kernel proofs of the frozen pins `ThmCofPins.ShHigh` (node n43) and `ThmCofPins.ShZero` (node n46),
unit. Fresh namespace `ShPinsPf1159`; nothing is restated from the frozen files. -/

namespace ShPinsPf1159

open Finset

/-- The product of a tuple (one prime from each band) is at least `1`. -/
theorem one_le_av (X : Dirty.Data) (a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) :
    1 ≤ TypeI.av a := by
  unfold TypeI.av
  apply Nat.one_le_iff_ne_zero.mpr
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact (Finset.mem_filter.mp (a i).2).2.ne_zero

/-- The pin `ThmCofPins.ShHigh`: `S_h = 0` for `h > ⌊2x⌋₊ + |ν|`, for every real `x`. -/
theorem shHigh : ThmCofPins.ShHigh := by
  intro X ξ G ν x h hh
  unfold ThmCof.Sh
  apply Finset.sum_eq_zero
  intro a _
  rw [ite_eq_right_iff]
  rintro ⟨_, hle⟩
  exfalso
  have hav : 1 ≤ TypeI.av a := one_le_av X a
  -- `m = h - |ν| ≥ 1`, and `m ≤ (av a) h - ν ≤ 2x`, so `m ≤ ⌊2x⌋₊`
  have hgt : ν.natAbs < h := by omega
  have hm : ((h - ν.natAbs : ℕ) : ℝ) ≤ 2 * x := by
    have hmul : h ≤ TypeI.av a * h := Nat.le_mul_of_pos_left h hav
    have hmulR : (h : ℝ) ≤ ((TypeI.av a * h : ℕ) : ℝ) := by exact_mod_cast hmul
    have hnuR : (ν : ℝ) ≤ (ν.natAbs : ℝ) := by
      have h0 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
      rw [← Int.cast_natCast (R := ℝ) ν.natAbs]
      exact Int.cast_le.mpr h0
    have hsub : ((h - ν.natAbs : ℕ) : ℝ) = (h : ℝ) - (ν.natAbs : ℝ) := by
      rw [Nat.cast_sub hgt.le]
    have hle' : ((TypeI.av a * h : ℕ) : ℝ) - (ν : ℝ) ≤ 2 * x := by
      rw [Int.cast_sub, Int.cast_natCast] at hle
      exact hle
    linarith
  have hfl : h - ν.natAbs ≤ ⌊2 * x⌋₊ := Nat.le_floor hm
  omega

/-- `S_0 = 0` unless `x < -ν ≤ 2x`. -/
theorem shZero_exact : ∀ (X : Dirty.Data) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ),
    ¬ (x < ((-ν : ℤ) : ℝ) ∧ ((-ν : ℤ) : ℝ) ≤ 2 * x) → ThmCof.Sh X ξ G ν x 0 = 0 := by
  intro X ξ G ν x hn
  unfold ThmCof.Sh
  apply Finset.sum_eq_zero
  intro a _
  rw [ite_eq_right_iff]
  intro hc
  exfalso
  have e : ((((TypeI.av a * 0 : ℕ) : ℤ) - ν : ℤ) : ℝ) = ((-ν : ℤ) : ℝ) := by
    rw [Nat.mul_zero]
    push_cast
    ring
  rw [e] at hc
  exact hn hc

/-- The pin `ThmCofPins.ShZero`. -/
theorem shZero : ThmCofPins.ShZero := by
  refine ⟨?_, shZero_exact⟩
  intro X ξ G ν x hx
  apply shZero_exact
  rintro ⟨hlt, _⟩
  have h1 : ((-ν : ℤ) : ℝ) ≤ (ν.natAbs : ℝ) := by
    have h0 : -ν ≤ (ν.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs ν
    rw [← Int.cast_natCast (R := ℝ) ν.natAbs]
    exact Int.cast_le.mpr h0
  linarith

end ShPinsPf1159
