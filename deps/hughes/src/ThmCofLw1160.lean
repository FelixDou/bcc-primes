import ThmCofPins

namespace ThmCofLw1160

open Finset

theorem main : ThmCofPins.LwPin := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w n hn
    have hn0 : n ≠ 0 := by omega
    have hiff : (∀ p ∈ n.primeFactors, w < (p : ℝ)) ↔
        (∀ p : ℕ, p.Prime → p ∣ n → w < (p : ℝ)) := by
      constructor
      · intro h p hp hd
        exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩)
      · intro h p hp
        have hp' := Nat.mem_primeFactors.mp hp
        exact h p hp'.1 hp'.2.1
    simp only [Cof2.Lw, ArcsMS.RZ, hiff]
    split_ifs <;> simp
  · intro w
    simp [Cof2.Lw, ArcsMS.RZ]
  · intro w
    unfold Rough.cZ
    apply Finset.one_le_prod₀
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2.two_le
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    apply (one_le_div₀ (by linarith : (0 : ℝ) < p - 1)).mpr
    linarith
  · have hs : ((Icc 1 5).filter Nat.Prime : Finset ℕ) = {2, 3, 5} := by decide
    have hf : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
    unfold Rough.cZ
    rw [hf, hs]
    norm_num

end ThmCofLw1160
