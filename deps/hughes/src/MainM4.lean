import Mathlib
import CleanDefs

/-!
Frozen statements for M4 of Main.

Paper: the paper, line 640 (real, smooth, compactly supported psi_1)
and line 763 (Fourier inversion with e(v*s) = exp(2*pi*i*v*s)).

The order `∞ : WithTop ℕ∞` is the coercion of the top of ℕ∞. It means
all finite differentiability orders, and is strictly below the analytic
order `⊤ : WithTop ℕ∞`. No analytic hypothesis is imposed on psi.

Clean.PsiRep is imported unchanged. All measures in it are Lebesgue measure.
Only definitions and closed propositions occur here; there are no proofs.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace MainM4

/-- The same unscaled bump formula as CompactWitness.bump in Clean,
without importing that stage's proof module. -/
def bump (s : ℝ) : ℝ := expNegInvGlue (1 - s ^ 2)

/-- Closed pins for the smoothness order, a nonzero compact smooth bump,
the zero denominator convention, and both a true and a false PsiRep control. -/
def DefsPins : Prop :=
  (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) ∧
  (∞ : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) ∧
  (∀ ψ : ℝ → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ ↔ ∀ n : ℕ, ContDiff ℝ n ψ) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) bump ∧
  HasCompactSupport bump ∧
  bump 0 = Real.exp (-1) ∧
  bump (1 / 2) = Real.exp (-4 / 3) ∧
  0 < bump 0 ∧
  (∀ s : ℝ, 1 ≤ |s| → bump s = 0) ∧
  (∀ G : ℝ, G / 0 = 0) ∧
  Clean.PsiRep (fun _ : ℝ => 0) (fun _ : ℝ => (0 : ℂ)) 0 0 ∧
  (∀ G0 G1 : ℝ,
    ¬ Clean.PsiRep (fun _ : ℝ => 1) (fun _ : ℝ => (0 : ℂ)) G0 G1)

/-- M4: only real-valuedness, smoothness, and compact support are assumed.
The constants are chosen after psi, and are independent of s and V.
The bound in PsiRep is required for every real V > 0; V = 0 is excluded. -/
def M4 : Prop :=
  DefsPins ∧
  ∀ ψ : ℝ → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ →
    HasCompactSupport ψ →
    ∃ (g : ℝ → ℂ) (G0 G1 : ℝ), Clean.PsiRep ψ g G0 G1

/-- Non-vacuity independently of M4: a nonzero member of its exact domain.
Once M4 is proved, applying its second conjunct to this witness supplies g. -/
def M4NonVac : Prop :=
  ∃ ψ : ℝ → ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ ∧
    HasCompactSupport ψ ∧
    ψ ≠ (fun _ : ℝ => 0)

end MainM4
