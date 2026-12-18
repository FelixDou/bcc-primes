import ProgressionGrowth893
import TypeIPlan

namespace ProgressionProof893
open Dirty TypeI Finset

lemma progressionSum893 (X : Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (y : ℕ) (Z : ℝ)
    (hZ : 0 ≤ Z)
    (hν : Nat.Coprime y ν.natAbs ∨ ∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν)
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    (∑ N ∈ (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖)
      ≤ (Z / y) * (∑ a : Tuple893 X, (1 : ℝ) / av a) + Fintype.card (Tuple893 X) := by
  classical
  let S := (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)])
  calc (∑ N ∈ S, ‖Fb X ξ γ N‖)
      ≤ ∑ N ∈ S, ∑ a : Tuple893 X, if av a ∣ N then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro N _
        exact fbNorm893 X ξ γ hξ hγ N
    _ = ∑ a : Tuple893 X, ((S.filter (fun N => av a ∣ N)).card : ℝ) := by
        rw [sum_comm]
        simp only [sum_boole]
    _ ≤ ∑ a : Tuple893 X, (Z / ((av a : ℝ) * y) + 1) := by
        apply sum_le_sum
        intro a _
        have hs : S.filter (fun N => av a ∣ N) =
            (Icc 1 ⌊Z⌋₊).filter (fun N : ℕ => av a ∣ N ∧ (N : ℤ) ≡ ν [ZMOD (y : ℤ)]) := by
          ext N
          simp [S, and_assoc, and_left_comm, and_comm]
        rw [hs]
        exact oneTupleCount893 a y ν Z hZ hν
    _ = ∑ a : Tuple893 X, ((Z / y) * ((1 : ℝ) / av a) + 1) := by
        apply sum_congr rfl
        intro a _
        simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]
    _ = (Z / y) * (∑ a : Tuple893 X, (1 : ℝ) / av a) + Fintype.card (Tuple893 X) := by
        rw [sum_add_distrib, ← mul_sum]
        simp

theorem estimate893 : TypeIPlan.ProgressionEstimate := by
  classical
  intro K θ cA v ν _hK _hθ0 hθ hcA _hν
  obtain ⟨x0, hx0, hTuple⟩ := tupleThreshold893 K θ hθ
  refine ⟨cA * max v 0 ^ K + 1, x0, ?_, hx0, ?_⟩
  · have hv : 0 ≤ max v 0 ^ K := pow_nonneg (le_max_right _ _) _
    positivity
  · intro x hx X hX f ξ γ y hB hV hAvoid hξ hγ hy hQ
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hx0.trans hx)
    have hZ : 0 ≤ cA * x := mul_nonneg hcA.le hxpos.le
    have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hm := massBound893 X K hX v hV
    have hn := hTuple x hx X hX f hB y hy hQ
    calc (∑ N ∈ (Icc 1 ⌊cA * x⌋₊).filter
          (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), ‖Fb X ξ γ N‖)
        ≤ (cA * x / y) * (∑ a : Tuple893 X, (1 : ℝ) / av a) + Fintype.card (Tuple893 X) :=
          progressionSum893 X ξ γ ν y (cA * x) hZ hAvoid hξ hγ
      _ ≤ (cA * x / y) * max v 0 ^ K + x / y :=
          add_le_add (mul_le_mul_of_nonneg_left hm (div_nonneg hZ hypos.le)) hn
      _ = (cA * max v 0 ^ K + 1) * x / y := by ring

end ProgressionProof893
