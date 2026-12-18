import EndWeights577
import EndBijRemaining577

namespace ComposeList577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
-- Local elaborator hint only; the frozen definition and kernel statement are unchanged.
set_option allowUnsafeReducibility true
attribute [local reducible] Dirty.setup

private theorem coefficient (hw : Weights) (X : Data) (a b : Tup X) :
    (C (setup X) ^ 2 * edgeC X) *
      (∏ i : Fin X.K,
        ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p ∈ S, (1 : ℝ) / p) = (∏ i : Fin X.K, Vb X i ^ 2)⁻¹ * wAB X a b := by
  rw [hw X]
  simp only [wAB, pow_add, mul_inv_rev, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

theorem lists (hw : Weights) (hm : JoinedTupleMass) : ListPair := by
  classical
  intro X k L A0 ν M N σ α β hi
  let z : ℕ → ℕ → ℂ := fun a b =>
    sig σ a * (starRingEnd ℂ) (sig σ b) * Dprim k L A0 ν α β M N a b
  let c : ℂ := (C (setup X) ^ 2 * edgeC X : ℝ)
  calc
    listSum X k L A0 ν M N σ α β = c *
      (∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H ∧ JoinedG X G H),
          (1 / (DprodG X G H : ℂ)) * z (aprodG X G H) (bprodG X G H)) := by
      unfold listSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro G hG
      apply Finset.sum_congr (by ext; simp)
      intro H hH
      dsimp [c, z]
      push_cast
      ring
    _ = c * (∑ a : Tup X, ∑ b : Tup X, if Nat.Coprime (aval a) (aval b) then
        ((∏ i : Fin X.K,
          ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
            ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * z (aval a) (aval b) else 0) := by
      apply congrArg (fun t : ℂ => c * t)
      convert hm X z hi using 1 <;>
        apply Finset.sum_congr (by ext; simp) <;>
        intro u hu <;>
        apply Finset.sum_congr (by ext; simp) <;>
        intro v hv <;>
        first | rfl | (split_ifs <;> rfl)
    _ = pairSum X k L A0 ν M N σ α β := by
      unfold pairSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro a ha
      apply Finset.sum_congr (by ext; simp)
      intro b hb
      split_ifs with h
      · have hc := congrArg (fun r : ℝ => (r : ℂ)) (coefficient hw X a b)
        push_cast at hc
        dsimp [c, z]
        push_cast
        linear_combination hc *
          (sig σ (aval a) * (starRingEnd ℂ) (sig σ (aval b)) *
            Dprim k L A0 ν α β M N (aval a) (aval b))
      · simp only [mul_zero]

end ComposeList577
