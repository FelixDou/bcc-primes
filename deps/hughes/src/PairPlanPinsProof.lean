import PairPlanDefs

/-!
# Proof of the closed pins `EnginePairPlan.DefsPins` of the frozen `PairPlanDefs` (n23)

Imports the frozen `PairPlanDefs` by name. Fresh namespace `EnginePairPlanPinsProof`.
-/

namespace EnginePairPlanPinsProof

open Reg Count Dirty Engine EngineRoot EnginePair EnginePairPlan

/-- `EnginePairPlan.DefsPins`. -/
theorem defsPins : EnginePairPlan.DefsPins := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `3 * 2 / 6 ^ 2 = 1 / 6`
    simp only [ivlLen]
    norm_num
  · -- `⌊(7/4) / (1/6)⌋ = ⌊21/2⌋ = 10`
    simp only [ivl, ivlLen]
    rw [Int.floor_eq_iff]
    norm_num
  · -- `⌊(-7/4) / (1/6)⌋ = ⌊-21/2⌋ = -11`
    simp only [ivl, ivlLen]
    rw [Int.floor_eq_iff]
    norm_num
  · -- `⌊(4/7) / (1/6)⌋ = ⌊24/7⌋ = 3`
    simp only [ivl, ivlLen]
    rw [Int.floor_eq_iff]
    norm_num
  · -- `P_1 = 0`: `5 / 0 = 0`
    simp [ivl, ivlLen]
  · -- `A = 0`: `6 / 0 = 0`
    simp [ivlLen]
  · -- `A = 0`: `(7/4) / 0 = 0`
    simp [ivl, ivlLen]
  · intro X A B f
    funext x
    simp [restr]
  · intro X A B f
    funext x
    simp [restr]
  · intro X A B
    simp [nOver]
  · intro X A B M
    simp [trOver]
  · intro X A B
    simp [nOver, Finset.card_univ]

end EnginePairPlanPinsProof
