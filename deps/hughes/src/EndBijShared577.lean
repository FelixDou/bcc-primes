import EndDefs

/-! Shared definitions for Bij, paper lines 934-947 and 1031. No proofs. -/
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

open Classical in
noncomputable def listSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
    ∑ G' ∈ Finset.univ.filter (fun G' : Finset (Site X) => IsG (setup X) G' ∧ JoinedG X G G'),
      ((C (setup X) ^ 2 * edgeC X / (DprodG X G G' : ℝ) : ℝ) : ℂ) *
        sig σ (aprodG X G G') * (starRingEnd ℂ) (sig σ (bprodG X G G')) *
          Dprim k L A0 ν α β M N (aprodG X G G') (bprodG X G G')

open Classical in
noncomputable def scaleSum (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ) : ℂ :=
      ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
        ∑ G' ∈ Finset.univ.filter (fun G' : Finset (Site X) =>
            IsG (setup X) G' ∧ JoinedG X G G' ∧
              (2 : ℝ) ^ j ≤ DprodG X G G' ∧ (DprodG X G G' : ℝ) < 2 * 2 ^ j),
          ((C (setup X) ^ 2 * edgeC X * ((2 : ℝ) ^ j / (DprodG X G G' : ℝ)) : ℝ) : ℂ) *
            sig σ (aprodG X G G') * (starRingEnd ℂ) (sig σ (bprodG X G G')) *
              Dprim k L A0 ν α β M N (aprodG X G G') (bprodG X G G')

end EngineEndPlan
