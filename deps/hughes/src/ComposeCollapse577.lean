import EndWindow577
import EndBijRemaining577

namespace ComposeCollapse577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
-- Local elaborator hint only; the frozen definition and kernel statement are unchanged.
set_option allowUnsafeReducibility true
attribute [local reducible] Dirty.setup

private theorem dpos (X : Data) (G H : Finset (Site X)) : 0 < DprodG X G H := by
  unfold DprodG
  apply Finset.prod_pos
  intro q hq
  exact (Finset.mem_filter.mp q.2.2).2.pos

private theorem windowC (hw : Window) (n D : ℕ) (hD : 1 ≤ D) (hn : D < 2 ^ n) :
    ∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
      (((2 : ℂ) ^ j / D) *
        (if (2 : ℝ) ^ j ≤ D ∧ (D : ℝ) < 2 * 2 ^ j then 1 else 0)) = 1 / D := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (hw n D hD hn)
  push_cast at h
  simpa only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using h

theorem collapse (hw : Window) (ho : JoinedOmission) : Collapse := by
  classical
  intro X k L A0 ν M N σ α β n hb
  simp only [scaleSum, listSum, Finset.sum_filter]
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G hGmem
  by_cases hG : IsG (setup X) G
  · simp only [hG, ite_true]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro H hHmem
    by_cases hH : IsG (setup X) H ∧ JoinedG X G H
    · simp only [hH.1, hH.2, true_and, if_true]
      have hD : 1 ≤ DprodG X G H := dpos X G H
      have hn := hb G hG (DprodG X G H) (ho X G H hG hH.1 hH.2)
      have ht := windowC hw n (DprodG X G H) hD hn
      let c : ℂ := (C (setup X) ^ 2 * edgeC X : ℝ)
      let z : ℂ := sig σ (aprodG X G H) *
        (starRingEnd ℂ) (sig σ (bprodG X G H)) *
          Dprim k L A0 ν α β M N (aprodG X G H) (bprodG X G H)
      calc
        _ = (∑ j ∈ Finset.range n, ((2 : ℂ) ^ j)⁻¹ *
              (((2 : ℂ) ^ j / (DprodG X G H : ℂ)) *
                (if (2 : ℝ) ^ j ≤ DprodG X G H ∧
                  (DprodG X G H : ℝ) < 2 * 2 ^ j then 1 else 0))) * (c * z) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> simp [c, z] <;> ring
        _ = _ := by rw [ht]; simp [c, z]; ring
    · have hh : ¬ (IsG (setup X) H ∧ JoinedG X G H) := hH
      simp only [hH, if_false]
      apply Finset.sum_eq_zero
      intro j hj
      have : ¬ (IsG (setup X) H ∧ JoinedG X G H ∧
          (2 : ℝ) ^ j ≤ DprodG X G H ∧ (DprodG X G H : ℝ) < 2 * 2 ^ j) := by
        intro h
        exact hh ⟨h.1, h.2.1⟩
      simp only [this, if_false]
  · simp only [hG, ite_false, Finset.sum_const_zero]

end ComposeCollapse577
