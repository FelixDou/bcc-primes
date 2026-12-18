import Split608Terms

namespace Split608
open Dirty EngineEnd EngineHead

/-- Exact frozen target: the paper lines 885–898. -/
theorem split : EngineHead.Split := by
  classical
  intro X k L A0 ν M N ξ α β hM hN hν hα hβ
  unfold QXi QMaj copSum gcdSum
  rw [← mul_sub, ← mul_add]
  congr 1
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  by_cases hab : Nat.Coprime (aval a) (aval b)
  · simp only [if_pos hab, add_zero]
    rw [← mul_sub, mul_assoc,
      full_difference k L A0 ν M N α β (aval a) (aval b)
        (aval_pos a) hab hM hN hν hα hβ]
  · simp only [if_neg hab, zero_add]
    rw [← mul_sub]
    congr 1
    simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]

end Split608
