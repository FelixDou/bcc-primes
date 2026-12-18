import PairPlanDefs

/-!
# Loc (the paper lines 1013-1023): localized moments to pairings, for any banded matrix

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

For a matrix `M` on the arithmetic states that is banded for a block index `blk` (a nonzero entry joins
blocks at distance `≤ W`), blocks of at most `Nb` states, `R ≥ 1` and `|f| ≤ S`:
`|⟨f, M f⟩_*| ≤ (2W+1)^(1/2) ‖f‖_*^(2 - 1/R) |C_*^2 tr (M M^*)^R|^(1/(2R)) (Nb S^2)^(1/(2R))`.
Proof plan (lines 1013-1023): `f = ∑_j f_j`; `⟨f_j, M f⟩ = ⟨f_j, M h_j⟩` with `h_j` the restriction to blocks
within `W` of `j`; `Engine.H` (b) bounds each term by `‖h_j‖ ‖f_j‖^(1-1/R) m_j^(1/(2R))`; node H (a) gives
`m_j ≤ tr_j #_j S^2`; node Hol sums over `j`; `∑_j ‖h_j‖^2 ≤ (2W+1) ‖f‖^2`, `∑_j ‖f_j‖^2 = ‖f‖^2`,
`∑_j tr_j = tr`. For `M = AAnu` the trace term is exactly `momentA` (by definition).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- Loc: the pairing of a banded matrix is bounded by the norm, the moment and the block size. -/
def Loc : Prop :=
  Engine.H →
  ∀ (X : Data) (A B : ℝ) (M : Matrix (AState X A B) (AState X A B) ℂ) (blk : AState X A B → ℤ)
    (W R : ℕ) (S Nb : ℝ) (f : AState X A B → ℂ),
    1 ≤ R → (∀ x y, M x y ≠ 0 → |blk x - blk y| ≤ (W : ℤ)) → (∀ x, ‖f x‖ ≤ S) →
    (∀ j : ℤ, ((Finset.univ.filter (fun x => blk x = j)).card : ℝ) ≤ Nb) →
    ‖pairStar X M f‖ ≤
      Real.sqrt (2 * (W : ℝ) + 1) * normStar X f ^ (1 - 1 / (2 * (R : ℝ))) *
        ‖((C (setup X) ^ 2 : ℝ) : ℂ) * ∑ x, ((M * Mᴴ) ^ R) x x‖ ^ (1 / (2 * (R : ℝ))) *
          (Nb * S ^ 2) ^ (1 / (2 * (R : ℝ)))

end EnginePairPlan
