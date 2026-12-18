import FundLemmaDefs

/-!
Statement plan for the real beta sieve. `true` means lower and `false` upper.
The only recursive definition is B; no dimension hypothesis is transported down it.
All depth sets refer to the original D and z. Indices of ordered primes start at 1.
The Props below are obligations, not assertions or proofs.
-/

namespace FundLemmaPlan

open Finset FundLemma
open Classical

noncomputable def admitted (beta : ℝ) (lower : Bool) (y z : ℝ) : Finset ℕ :=
  (primesLT z).filter fun p => lower = true ∨ (p : ℝ) ^ (beta + 1) < y

/-- The sets in (1), for every real beta, y, z. -/
noncomputable def B (beta : ℝ) (lower : Bool) (y z : ℝ) : Finset ℕ :=
  insert 1 ((admitted beta lower y z).attach.biUnion fun p =>
    (B beta (!lower) (y / p.1) p.1).image (p.1 * ·))
termination_by ⌈z⌉₊
decreasing_by
  rw [Nat.ceil_natCast]
  exact Finset.mem_range.mp
    ((Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).1)

noncomputable def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)

noncomputable def sieve (beta : ℝ) (lower : Bool) (y z : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (B beta lower y z).filter (fun d => d ∣ m), mu d

noncomputable def indicator (z : ℝ) (m : ℕ) : ℝ :=
  if ∀ p ∈ primesLT z, ¬ p ∣ m then 1 else 0

noncomputable def main (beta : ℝ) (lower : Bool) (g : ℕ → ℝ) (y z : ℝ) : ℝ :=
  ∑ d ∈ B beta lower y z, mu d * gm g d

noncomputable def ordered (T : Finset ℕ) : List ℕ := T.sort (· ≥ ·)

noncomputable def primeAt (T : Finset ℕ) (m : ℕ) : ℕ :=
  (ordered T).getD (m - 1) 1

noncomputable def prefixProd (T : Finset ℕ) (m : ℕ) : ℝ :=
  (((ordered T).take m).prod : ℕ)

noncomputable def cut (beta : ℝ) (T : Finset ℕ) (m : ℕ) : ℝ :=
  prefixProd T m * (primeAt T m : ℝ) ^ beta

/-- The first failed test of the parity of n, with no test at the other parity. -/
noncomputable def failures (beta D z : ℝ) (n : ℕ) : Finset (Finset ℕ) :=
  ((primesLT z).powersetCard n).filter fun T =>
    0 < n ∧ D ≤ cut beta T n ∧
      ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → cut beta T m < D

noncomputable def term (g : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  (∏ p ∈ T, g p) * V g (primeAt T T.card)

noncomputable def Vn (beta : ℝ) (g : ℕ → ℝ) (D z : ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ failures beta D z n, term g T

/-- A free cutoff, without a dimension condition at any recursive sub-level. -/
noncomputable def VnCut (beta : ℝ) (g : ℕ → ℝ) (D z L : ℝ) (n : ℕ) : ℝ :=
  ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)), term g T

noncomputable def primeSum (g : ℕ → ℝ) (z L : ℝ) : ℝ :=
  ∑ p ∈ (primesLT z).filter (fun p : ℕ => L ≤ (p : ℝ)), g p

noncomputable def rho (beta : ℝ) : ℝ := (beta - 1) / (beta + 1)

noncomputable def sifting (D z : ℝ) : ℝ := Real.log D / Real.log z

noncomputable def zn (beta z : ℝ) (n : ℕ) : ℝ :=
  z ^ (rho beta ^ ((n : ℝ) / 2))

noncomputable def delta (beta D z : ℝ) (n : ℕ) : ℝ :=
  ((sifting D z - 1) / (beta - 1)) * rho beta ^ ((n + 1) / 2)

def admissibleDensity (g : ℕ → ℝ) (z : ℝ) : Prop :=
  ∀ p ∈ primesLT z, 0 ≤ g p ∧ g p < 1

def parityRange (beta D z : ℝ) (n : ℕ) : Prop :=
  if n % 2 = 0 then beta ≤ sifting D z else beta + 1 ≤ sifting D z

noncomputable def decay : ℝ := Real.exp (10 / 9) / 9

/-- (2)-(3). The pointwise assertion includes m=0 and needs no positivity of y.
The level assertion needs beta>=1 and 2<=z<=y; otherwise even d=1 can fail. -/
def SieveSupport : Prop :=
  (∀ (beta y z : ℝ) (m : ℕ),
    sieve beta true y z m ≤ indicator z m ∧ indicator z m ≤ sieve beta false y z m) ∧
  (∀ (beta y z : ℝ) (lower : Bool) (d : ℕ), d ∈ B beta lower y z →
    Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z) ∧
  (∀ (beta y z : ℝ) (lower : Bool), 1 ≤ beta → 2 ≤ z → z ≤ y →
    B beta lower y z ⊆ lvl z y) ∧
  B 2 true 24 4 = {1, 2, 3} ∧ B 2 true 25 4 = {1, 2, 3, 6} ∧
  B 2 false 8 3 = {1} ∧ B 2 false (17 / 2) 3 = {1, 2}

/-- (4), a finite weighted transfer. No sign or dimension condition on g or X. -/
def SequenceBounds : Prop :=
  ∀ beta z D : ℝ, 1 ≤ beta → 2 ≤ z → z ≤ D →
    ∀ (g : ℕ → ℝ) (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ),
      (∀ m ∈ A, 0 ≤ a m) →
      X * main beta true g D z - Rem A a X g z D ≤ S A a z ∧
      S A a z ≤ X * main beta false g D z + Rem A a X g z D

/-- (5), unrolled identities. The finite sum includes every possible depth; n=0
is explicitly zero. Positivity is separate from the algebraic identities. -/
def MainTermIdentity : Prop :=
  (∀ (beta D z : ℝ) (g : ℕ → ℝ),
    V g z = main beta true g D z +
      ∑ n ∈ (range ((primesLT z).card + 1)).filter (fun n => n % 2 = 0), Vn beta g D z n) ∧
  (∀ (beta D z : ℝ) (g : ℕ → ℝ),
    V g z = main beta false g D z -
      ∑ n ∈ (range ((primesLT z).card + 1)).filter (fun n => n % 2 = 1), Vn beta g D z n) ∧
  (∀ (beta D z : ℝ) (g : ℕ → ℝ) (n : ℕ), admissibleDensity g z → 0 ≤ Vn beta g D z n) ∧
  (∀ (beta D z : ℝ) (g : ℕ → ℝ), Vn beta g D z 0 = 0) ∧
  (∀ g : ℕ → ℝ, Vn 2 g 24 4 2 = g 2 * g 3 ∧
    Vn 2 g 24 4 1 = g 3 * (1 - g 2)) ∧
  ordered {2, 3, 5} = [5, 3, 2] ∧ primeAt {2, 3, 5} 2 = 3 ∧
  prefixProd {2, 3, 5} 2 = 15 ∧ cut 2 {2, 3, 5} 2 = 135

/-- (6). Lemma 6.5, Corollary 6.6, its parity-dependent simplification, and
vanishing. All parameters in these bounds are top-level parameters. -/
def Localisation : Prop :=
  (∀ (beta D z : ℝ) (n : ℕ) (T : Finset ℕ),
    1 < beta → 0 < D → 2 ≤ z → T ∈ failures beta D z n →
    (∀ l : ℕ, 1 ≤ l → l < n → l % 2 = (n - 1) % 2 →
      prefixProd T l < D * z ^ (-(sifting D z - 1) * rho beta ^ (l / 2))) ∧
    z ^ delta beta D z n ≤ (primeAt T n : ℝ) ∧
    (parityRange beta D z n → zn beta z n ≤ (primeAt T n : ℝ))) ∧
  (∀ (beta D z : ℝ) (n : ℕ), 1 < beta → 0 < D → 2 ≤ z →
    (n : ℝ) ≤ sifting D z - beta →
    failures beta D z n = ∅ ∧ ∀ g : ℕ → ℝ, Vn beta g D z n = 0)

/-- (7). The first bound uses a free L and no Dim. The second is the prime-sum
log bound. The last two use Dim only at the original z, including zn<2. -/
def OneDepthBound : Prop :=
  (∀ (beta D z L : ℝ) (g : ℕ → ℝ) (n : ℕ),
    0 < n → admissibleDensity g z →
    VnCut beta g D z L n ≤ V g L * primeSum g z L ^ n / (n.factorial : ℝ)) ∧
  (∀ (z L : ℝ) (g : ℕ → ℝ), L ≤ z → admissibleDensity g z →
    primeSum g z L ≤ Real.log (V g L / V g z)) ∧
  (∀ (kappa K z : ℝ) (g : ℕ → ℝ) (n : ℕ),
    0 < kappa → 1 ≤ K → 2 ≤ z → admissibleDensity g z → Dim g kappa K z →
    V g (zn (9 * kappa + 1) z n) ≤ V g z * K * Real.exp ((n : ℝ) / 9)) ∧
  (∀ (kappa K D z : ℝ) (g : ℕ → ℝ) (n : ℕ),
    0 < kappa → 1 ≤ K → 0 < D → 2 ≤ z → 0 < n →
    admissibleDensity g z → Dim g kappa K z → parityRange (9 * kappa + 1) D z n →
    Vn (9 * kappa + 1) g D z n ≤
      V g z * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)))

/-- (8), lower weight bound. B depends on kappa,D,z only, never on g or K. -/
def LowerWeight : Prop :=
  ∀ kappa K z D : ℝ, 0 < kappa → 1 ≤ K → 2 ≤ z → 0 < D →
    9 * kappa + 1 ≤ sifting D z →
    ∀ g : ℕ → ℝ, admissibleDensity g z → Dim g kappa K z →
      (1 - Real.exp (9 * kappa - sifting D z) * K ^ 10) * V g z ≤
        main (9 * kappa + 1) true g D z

/-- (8), upper weight bound: the range is s>=beta+1. -/
def UpperWeight : Prop :=
  ∀ kappa K z D : ℝ, 0 < kappa → 1 ≤ K → 2 ≤ z → 0 < D →
    9 * kappa + 2 ≤ sifting D z →
    ∀ g : ℕ → ℝ, admissibleDensity g z → Dim g kappa K z →
      main (9 * kappa + 1) false g D z ≤
        (1 + Real.exp (9 * kappa - sifting D z) * K ^ 10) * V g z

end FundLemmaPlan
