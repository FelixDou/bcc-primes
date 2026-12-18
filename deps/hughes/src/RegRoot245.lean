import RegChain
import RegVacuum

/-!
The T3 root `Reg.Root` (node n18, RegChain.lean) from four frozen lemma statements, taken as
hypotheses in this order: `VacuumIdentity` (n16), `VacuumNorm` (n17), `Submult` (n21),
`LiftNorm` (n24). Nothing else is assumed and none of them is reproved here.
-/

namespace Reg

open Matrix

theorem root_of (hVI : VacuumIdentity) (hVN : VacuumNorm) (hSub : Submult) (hLN : LiftNorm) :
    Root := by
  intro D AAA hLA hJS hV hnu R c hc
  -- (eq:liftnorm): each bound of `M_B^{St,I}` bounds `Π_B A^{St,I} Π_B`, with `B = K R`.
  have hc' : ∀ St I, IsBound (PiB D (D.K * R) * ASI D AAA St I * PiB D (D.K * R)) (c St I) :=
    fun St I => hLN D AAA St I (D.K * R) (c St I) (hc St I)
  -- (eq:submult) at `B = K R`: part (ii) sums the bounds, part (i) bounds the vacuum expression.
  obtain ⟨h1, h2⟩ := hSub D AAA hJS R (D.K * R) le_rfl
  have hbound : IsBound (PiB D (D.K * R) * bA D AAA * PiB D (D.K * R)) (∑ St, ∑ I, c St I) :=
    h2 c hc'
  have hmain := h1 _ hbound
  -- T2: `M_R = ⟨u, (A A^*)^R u⟩` and `‖u‖² ≤ 1`.
  rw [hVI D AAA hLA R]
  have hnorm : normSq (bu D) ≤ 1 := (hVN D hV hnu).2.2.2
  have hnn : 0 ≤ (∑ St, ∑ I, c St I) ^ (2 * R) := pow_nonneg hbound.1 _
  calc ‖star (bu D) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ bu D)‖
      ≤ normSq (bu D) * (∑ St, ∑ I, c St I) ^ (2 * R) := hmain
    _ ≤ 1 * (∑ St, ∑ I, c St I) ^ (2 * R) := mul_le_mul_of_nonneg_right hnorm hnn
    _ = (∑ St, ∑ I, c St I) ^ (2 * R) := one_mul _

end Reg
