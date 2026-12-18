import PairPlanDefs

/-!
# H (the paper lines 1013-1015): the moment bound on the states over one interval

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

(a) Spectral step, from the closed `Engine.H` (c): for every matrix `M` on the arithmetic states (the paper's
`𝒜`), `𝔅 = M M^*`, `R ≥ 1`, every set `T` of positions (the paper's interval `I_j`) and every `f` with
`|f| ≤ S`, the restriction `f_T` satisfies `Re ⟨f_T, 𝔅^R f_T⟩_* ≤ C_*^2 tr_T #_T S^2`, with
`tr_T = ∑_{posA x ∈ T} Re 𝔅^R(x,x)` and `#_T` the number of states over `T`. (`𝔅^R` is positive
semidefinite, so the pairing is real; the statement bounds its real part.)
(b) Count: `#_T ≤ #(box ∩ T) · (log_2 (16 A))^(K (J+1))`. A state over `P` is a list with `J+1` primes in each
band, all dividing `P_1 ≤ 16 A`; each band has at most `ω(P_1) ≤ log_2 (16 A)` such primes.
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

open Classical in
/-- H: the per-interval spectral bound (from `Engine.H`) and the number of states per interval. -/
def H : Prop :=
  (Engine.H →
    ∀ (X : Data) (A B : ℝ) (M : Matrix (AState X A B) (AState X A B) ℂ) (R : ℕ) (T : Set Vec)
      (S : ℝ) (f : AState X A B → ℂ),
      1 ≤ R → (∀ x, ‖f x‖ ≤ S) →
      (pairStar X ((M * Mᴴ) ^ R) (restr T f)).re ≤
        C (setup X) ^ 2 * trOver X A B T ((M * Mᴴ) ^ R) * (nOver X A B T : ℝ) * S ^ 2) ∧
  (∀ (X : Data) (A B : ℝ) (T : Set Vec), 1 ≤ A →
    (nOver X A B T : ℝ) ≤
      (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) * Real.logb 2 (16 * A) ^ (X.K * (X.J + 1)))

end EnginePairPlan
