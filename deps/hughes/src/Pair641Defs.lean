import HeadPlan602
import Tau2Stmt

/-! Local notation for the proof of the frozen PairBound. -/

set_option linter.unusedVariables false

namespace PairBound641

open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

abbrev PairPos := (ℕ × ℕ) × (ℕ × ℕ)
noncomputable def tau (n : ℕ) : ℝ := (Nat.divisors n).card
noncomputable def A (M : ℝ) : Finset ℕ := Finset.Icc 1 ⌊2*M⌋₊
noncomputable def Pbox (M N : ℝ) : Finset (ℕ × ℕ) := (A M).product (A N)
noncomputable def Bbox (M N : ℝ) : Finset PairPos :=
  (Pbox M N).product (Pbox M N)
def prod1 (q : PairPos) : ℕ := q.1.1*q.1.2
def prod2 (q : PairPos) : ℕ := q.2.1*q.2.2
noncomputable def wt (α β : ℤ → ℂ) (q : PairPos) : ℝ :=
  ‖α (q.1.1:ℤ)‖ * ‖α (q.2.1:ℤ)‖ *
    ‖β (q.1.2:ℤ)‖ * ‖β (q.2.2:ℤ)‖
def detval (a b : ℕ) (q : PairPos) : ℤ :=
  (b:ℤ)*(prod1 q:ℤ) - (a:ℤ)*(prod2 q:ℤ)
def Raw (ν : ℤ) (a b : ℕ) (q : PairPos) : Prop :=
  rawQ ν a b (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ)
def Det (ν : ℤ) (a b : ℕ) (q : PairPos) : Prop :=
  Nat.Coprime a b ∧ detval a b q = ν*((a:ℤ)-b)
noncomputable def RF (M N : ℝ) (ν : ℤ) (l h : ℕ) : Finset (ℕ × ℕ) :=
  (Pbox M N).filter (fun p => ((p.1*p.2:ℕ):ℤ) = (l:ℤ)*(h:ℤ)-ν)
noncomputable def CF (M N : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Pbox M N).filter (fun p => p.1*p.2 = n)
noncomputable def E (D a b : ℕ) (W : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 D).product (Finset.Icc 1 D)).filter
    (fun uv => |(b:ℝ)*(uv.1:ℝ)-(a:ℝ)*(uv.2:ℝ)| ≤ W)


end PairBound641
