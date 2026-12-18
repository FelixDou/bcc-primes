import ThmCofPlan

/-!
Proof of the frozen `ThmCofPlan.Regroup` (node n45) from the frozen
`ThmCofPlan.RegroupOne` (node n42), fresh namespace. Both sides are sums over the tuples `a`;
exchange the sums and apply `RegroupOne` with `d = av a ≥ 1` (a product of primes) for each tuple.
No injectivity of `av` is used.
-/

namespace Fab61Regroup

open Dirty EngineEnd Finset

theorem av_ne_zero {X : Data} (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) : TypeI.av a ≠ 0 := by
  unfold TypeI.av
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact (Finset.mem_filter.mp (a i).2).2.ne_zero

theorem regroup_of (h1 : ThmCofPlan.RegroupOne) : ThmCofPlan.Regroup := by
  intro X ξ G γ ν x hx
  have hL : ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, G n * TypeI.Fb X ξ γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat) =
      ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, ξ (TypeI.av a) *
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, (if TypeI.av a ∣ (((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat then
          G n * γ ((((1 : ℕ) : ℤ) * (n : ℤ) + ν).toNat / TypeI.av a) else 0) := by
    simp only [TypeI.Fb, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have hR : ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs), γ h * ThmCof.Sh X ξ G ν x h =
      ∑ a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}, ξ (TypeI.av a) *
        ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
          (if x < ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
              ((((TypeI.av a * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
            γ h * G ((((TypeI.av a * h : ℕ) : ℤ) - ν).toNat) else 0) := by
    simp only [ThmCof.Sh, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro h _
    split_ifs <;> ring
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro a _
  have hd : 1 ≤ TypeI.av a := Nat.one_le_iff_ne_zero.mpr (av_ne_zero a)
  rw [h1 (TypeI.av a) G γ ν x hd hx]

end Fab61Regroup
