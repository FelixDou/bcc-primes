import ThmCofPlan

/-!
Proof of the frozen `ThmCofPlan.RegroupOne` (node n42), fresh namespace.
The substitution `n = d h - ν` is a bijection between the `n` of `(⌊x⌋, ⌊2x⌋]` with `d ∣ n + ν`
and the `h` of `[1, ⌊2x⌋ + |ν|]` with `x < d h - ν ≤ 2x`, when `x ≥ |ν| + 1` and `d ≥ 1`.
-/

namespace Fab61RegroupOne

open Finset

theorem mem_Ioc_floor {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
  rw [Finset.mem_Ioc, Nat.floor_lt hx0, Nat.le_floor_iff (by linarith)]

theorem regroupOne : ThmCofPlan.RegroupOne := by
  intro d G γ ν x hd hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hfl : ν.natAbs + 1 ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun n _ => (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d)
    (fun h _ => ((((d * h : ℕ) : ℤ) - ν).toNat)) ?_ ?_ ?_ ?_ ?_
  · -- the image of an admissible `n` is an admissible `h`
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    obtain ⟨hn1, hdv⟩ := hn
    have hn1' := hn1
    rw [Finset.mem_Ioc] at hn1'
    obtain ⟨k, hk⟩ := hdv
    have hN : ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (n : ℤ) + ν := by
      rw [Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; ring
    have hkd : (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    rw [hkd]
    have hk' : ((d * k : ℕ) : ℤ) = (n : ℤ) + ν := by rw [← hk, hN]
    have hm : ((((d * k : ℕ) : ℤ) - ν : ℤ) : ℝ) = (n : ℝ) := by
      rw [hk']; push_cast; ring
    rw [hm, ← mem_Ioc_floor hx0]
    refine ⟨?_, hn1⟩
    rw [Finset.mem_Icc]
    have hdk : (d * k : ℕ) = n + ν := by exact_mod_cast hk'
    constructor
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; push_cast at hk'; omega
      · exact h0
    · have : k ≤ d * k := Nat.le_mul_of_pos_left k hd
      omega
  · -- the image of an admissible `h` is an admissible `n`
    intro h hh
    rw [Finset.mem_filter] at hh ⊢
    obtain ⟨_, hlo, hhi⟩ := hh
    have hpos : (0 : ℤ) ≤ ((d * h : ℕ) : ℤ) - ν := by
      have : (0 : ℝ) < ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) := lt_of_le_of_lt hx0 hlo
      exact_mod_cast this.le
    have hcast : (((((d * h : ℕ) : ℤ) - ν).toNat : ℕ) : ℝ) = ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]
    refine ⟨?_, ?_⟩
    · rw [mem_Ioc_floor hx0, hcast]; exact ⟨hlo, hhi⟩
    · refine ⟨h, ?_⟩
      have : ((((1 : ℕ) : ℤ) * ((((d * h : ℕ) : ℤ) - ν).toNat : ℤ) + ν)) = ((d * h : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hpos]; push_cast; ring
      rw [this, Int.toNat_natCast]
  · -- left inverse
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, _⟩, k, hk⟩ := hn
    have hN : ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (n : ℤ) + ν := by
      rw [Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; ring
    have hkd : (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hkd]
    have hk' : ((d * k : ℕ) : ℤ) = (n : ℤ) + ν := by rw [← hk, hN]
    rw [hk']; simp
  · -- right inverse
    intro h hh
    rw [Finset.mem_filter] at hh
    obtain ⟨_, hlo, _⟩ := hh
    have hpos : (0 : ℤ) ≤ ((d * h : ℕ) : ℤ) - ν := by
      have : (0 : ℝ) < ((((d * h : ℕ) : ℤ) - ν : ℤ) : ℝ) := lt_of_le_of_lt hx0 hlo
      exact_mod_cast this.le
    have : ((((1 : ℕ) : ℤ) * ((((d * h : ℕ) : ℤ) - ν).toNat : ℤ) + ν)) = ((d * h : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hpos]; push_cast; ring
    simp only [this, Int.toNat_natCast]
    exact Nat.mul_div_cancel_left h (by omega)
  · -- the summands agree
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn1, _⟩, k, hk⟩ := hn
    have hN : ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat : ℤ) = (n : ℤ) + ν := by
      rw [Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; ring
    have hkd : (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / d = k := by
      rw [hk]; exact Nat.mul_div_cancel_left k (by omega)
    simp only [hkd]
    have hk' : ((d * k : ℕ) : ℤ) = (n : ℤ) + ν := by rw [← hk, hN]
    rw [hk', mul_comm]; simp

end Fab61RegroupOne
