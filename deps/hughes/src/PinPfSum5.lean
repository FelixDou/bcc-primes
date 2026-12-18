import Cof2Pins

/-! Kernel proof of the frozen pin `Cof2Pins.LwSum5` (node n53): at `w = 5`, for `n ∈ Icc 1 30`,
`Cof2.Lw 5 n = 15/4` on `{1, 7, 11, 13, 17, 19, 23, 29}` and `0` elsewhere, and the sum over `Icc 1 30` is `30`.
`cZ 5 = 2 · (3/2) · (5/4) = 15/4`; for `n ≠ 0`, `RZ 5 n` is the indicator of the bounded, decidable condition
`rough5 n` (every prime `p ≤ n` dividing `n` exceeds `5`), which `decide` evaluates on `Icc 1 30`. -/

namespace PinPfSum5

open Finset

theorem cZ5 : Rough.cZ 5 = 15 / 4 := by
  have hf : ⌊(5 : ℝ)⌋₊ = 5 := by simp
  have hs : (Icc 1 5).filter Nat.Prime = {2, 3, 5} := by decide
  unfold Rough.cZ
  rw [hf, hs]
  norm_num

/-- The rough condition at threshold `5` as a bounded, decidable condition on naturals. -/
def rough5 (n : ℕ) : Prop := ∀ p ∈ range (n + 1), p.Prime → p ∣ n → 5 < p

instance (n : ℕ) : Decidable (rough5 n) := by unfold rough5; infer_instance

theorem RZ5 (n : ℕ) (hn : n ≠ 0) : ArcsMS.RZ 5 n = if rough5 n then 1 else 0 := by
  unfold ArcsMS.RZ
  have key : (∀ p ∈ n.primeFactors, (5 : ℝ) < (p : ℝ)) ↔ rough5 n := by
    constructor
    · intro h p _ hp hpn
      exact_mod_cast h p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)
    · intro h p hp
      obtain ⟨hp1, hp2, _⟩ := Nat.mem_primeFactors.1 hp
      have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp2
      exact_mod_cast h p (mem_range.2 (by omega)) hp1 hp2
  by_cases h : rough5 n
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right h]

theorem termwise : ∀ n ∈ Icc 1 30,
    Cof2.Lw 5 n = if n ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) then 15 / 4 else 0 := by
  have key : ∀ n ∈ Icc 1 30, (rough5 n ↔ n ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ)) := by
    decide
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
  unfold Cof2.Lw
  rw [cZ5, RZ5 n hn0]
  by_cases h : rough5 n
  · rw [ite_eq_left h, ite_eq_left ((key n hn).1 h)]; norm_num
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((key n hn).2 h'))]; norm_num

theorem sum5 : Cof2Pins.LwSum5 := by
  refine ⟨termwise, ?_⟩
  rw [Finset.sum_congr rfl termwise, Finset.sum_ite_mem]
  have hI : Icc 1 30 ∩ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) =
      {1, 7, 11, 13, 17, 19, 23, 29} := by decide
  rw [hI]
  simp
  norm_num

end PinPfSum5
