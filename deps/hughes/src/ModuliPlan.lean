import ModuliDefs

/-!
Shared statement interface for the five steps of the moduli deduction.
Only definitions occur here. All thresholds follow the fixed data and precede
x, h and the initial tuple. K=N+1 includes the empty prefix N=0.
SieveBody and ModelBody hold for EVERY fixed B and N, without CofIn.
OneScale is where CofIn supplies B,N,C,x0, described by CofData.
The root consumes the five implications in order, adding no analytic input.
-/
namespace ModuliPlan

open Finset

noncomputable def k (κ : ℝ) : ℝ := min (κ / 2) (1 / 10)
noncomputable def w (N : ℕ) (κ x : ℝ) (i : Fin (N+1)) : ℝ :=
  Real.log x ^ k κ * (16 : ℝ) ^ i.val
noncomputable def sigma (N : ℕ) (κ x : ℝ) : ℝ := ∑ i, w N κ x i
noncomputable def sigmaPrefix (N : ℕ) (κ x : ℝ) : ℝ :=
  ∑ i : Fin N, w N κ x i.castSucc
noncomputable def wLast (N : ℕ) (κ x : ℝ) : ℝ := w N κ x (Fin.last N)
noncomputable def Y0 (N : ℕ) (κ x : ℝ) : ℝ := Real.exp ((3 / 2 : ℝ) * sigma N κ x)
noncomputable def phi (N : ℕ) (κ x : ℝ) : ℝ := x / Y0 N κ x
noncomputable def W (B x : ℝ) : ℝ := Real.log x ^ max B 1
noncomputable def z (B x : ℝ) : ℕ := ⌊W B x⌋₊ + 1
noncomputable def cW (B x : ℝ) : ℝ := Moduli.Lw (W B x) 1
noncomputable def sieveS (Ks : ℝ) : ℝ := 11 + 10 * Real.log Ks
noncomputable def sieveD (Ks B x : ℝ) : ℝ := (z B x : ℝ) ^ sieveS Ks
noncomputable def apPower (Ks B κ : ℝ) : ℝ :=
  (2 * sieveS Ks * max B 1 + 2) / k κ

open Classical in
/-- The half-open scale, with local coprimality and integer parity. -/
noncomputable def moduli (ν : ℤ) (N : ℕ) (κ x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊phi N κ x⌋₊).filter fun h : ℕ =>
    phi N κ x / 2 < (h : ℝ) ∧ Nat.Coprime h ν.natAbs ∧ Odd ((h : ℤ) + ν)

/-- For N=0 there is one empty tuple with product 1. -/
def Prefix (N : ℕ) (κ x : ℝ) :=
  (i : Fin N) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i.castSucc)}
noncomputable def prefixProd (N : ℕ) (κ x : ℝ) (a : Prefix N κ x) : ℕ :=
  ∏ i, (a i).val

def shifted (ν : ℤ) (h a p : ℕ) : ℤ := ((a * p * h : ℕ) : ℤ) - ν
noncomputable def y1 (ν : ℤ) (h a : ℕ) (x : ℝ) : ℝ :=
  (x + (ν : ℝ)) / ((a : ℝ) * h)
noncomputable def y2 (ν : ℤ) (h a : ℕ) (x : ℝ) : ℝ :=
  (2*x + (ν : ℝ)) / ((a : ℝ) * h)

/-- Last-band primes whose shifted product is in (x,2x]. -/
noncomputable def lastPrimes (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Finset ℕ :=
  (Moduli.band 2 (wLast N κ x)).filter fun p : ℕ =>
    x < (shifted ν h a p : ℝ) ∧ (shifted ν h a p : ℝ) ≤ 2*x

noncomputable def density (h : ℕ) (ν : ℤ) (q : ℕ) : ℝ :=
  if q = 2 ∨ q ∣ h ∨ (q : ℤ) ∣ ν then 0 else 1 / ((q : ℝ) - 1)

/-- Weights are added over fibers; positivity later gives injectivity. -/
noncomputable def siftSet (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Finset ℕ :=
  (lastPrimes ν N κ x h a).image fun p => (shifted ν h a p).toNat
noncomputable def siftWeight (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a n : ℕ) : ℝ :=
  ∑ p ∈ lastPrimes ν N κ x h a,
    if (shifted ν h a p).toNat = n then Real.log (p : ℝ) else 0
noncomputable def X (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : ℝ :=
  ∑ p ∈ lastPrimes ν N κ x h a, Real.log (p : ℝ)

/-- The weighted model count is cW times the rough log-p count for x>0.
Keeping the model itself prevents a new sieve in step iii. -/
noncomputable def weightedModel (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h a : ℕ) : ℝ :=
  ∑ p ∈ lastPrimes ν N κ x h a,
    Moduli.Lw (W B x) (shifted ν h a p).toNat * Real.log (p : ℝ)
noncomputable def modelMass (ν : ℤ) (N : ℕ) (B κ x : ℝ) (h : ℕ) : ℝ :=
  (Moduli.Sh (N+1) 2 (w N κ x)
    (fun n => ((Moduli.Lw (W B x) n : ℝ) : ℂ)) ν x h).re

/-- Properties of a CofIn witness at c=2, theta=1/4, exponent k κ,
and saving A+2. No sign on C is assumed. -/
def CofData (ν : ℤ) (A κ B : ℝ) (N : ℕ) (C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ (v : Fin (N+1) → ℝ) (wc : ℝ),
    (∃ t : Fin (N+1) → ℕ, StrictMono t ∧
      ∀ i, v i = Real.log x ^ k κ * (8 * (2 : ℝ)) ^ t i) →
    (∀ i, 2 * v i ≤ Real.log x ^ (1 / 4 : ℝ)) →
    Real.log x ^ B ≤ wc → wc ≤ Real.exp (Real.log x ^ (1 - k κ)) →
    ∑ h ∈ Icc 1 (⌊2*x⌋₊ + ν.natAbs),
      ‖Moduli.Sh (N+1) 2 v
        (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) ν x h‖ ≤
      C * x * Real.log x ^ (-(A+2))

/-- (i): one constant before every h, nu and real z. -/
def DimensionBody : Prop :=
  ∃ Ks : ℝ, 1 ≤ Ks ∧ ∀ (h : ℕ) (ν : ℤ) (z0 : ℝ), 2 ≤ z0 →
    FundLemma.Dim (density h ν) 1 Ks z0

def DensityPins : Prop :=
  density 1 1 2 = 0 ∧ density 1 1 3 = 1/2 ∧
  density 3 1 3 = 0 ∧ density 1 (-3) 3 = 0

def Dimension : Prop := Moduli.BandEst → DensityPins ∧ DimensionBody

/-- Geometry supplied with the sieve output so iii does not rederive the
last-band inclusion. All endpoints below are real, not natural quotients. -/
def SliceFacts (ν : ℤ) (N : ℕ) (κ x : ℝ) (h a : ℕ) : Prop :=
  0 < a ∧ 2 ≤ y1 ν h a x ∧
  wLast N κ x ≤ Real.log (y1 ν h a x) ∧
  Real.log (y2 ν h a x) ≤ 2 * wLast N κ x ∧
  Y0 N κ x / (2 * (a : ℝ)) ≤ y1 ν h a x ∧
  y2 ν h a x ≤ 4 * Y0 N κ x / (a : ℝ) ∧
  (ν.natAbs : ℝ) < (a : ℝ) * h ∧
  ∀ p : ℕ, p ∈ lastPrimes ν N κ x h a ↔
    p.Prime ∧ y1 ν h a x < (p : ℝ) ∧ (p : ℝ) ≤ y2 ν h a x

/-- (ii): E,xs depend on nu,kappa,B,N, never on x,h or the prefix.
The error retains cW; its growth is bounded using BandEst in iii. -/
def SieveBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ),
    ∃ E xs : ℝ, 0 ≤ E ∧ 2 ≤ xs ∧ ∀ x : ℝ, xs ≤ x →
      ∀ h ∈ moduli ν N κ x, ∀ a : Prefix N κ x,
        SliceFacts ν N κ x h (prefixProd N κ x a) ∧
        X ν N κ x h (prefixProd N κ x a) / 2 -
          E * cW B x * y2 ν h (prefixProd N κ x a) x * Real.log x ^ (-2 : ℝ) ≤
        weightedModel ν N B κ x h (prefixProd N κ x a)

def Sieve : Prop := Moduli.APIn → FundLemma.Lower → DimensionBody → SieveBody

/-- (iii): a positive lower bound uniform in every h in the scale. -/
def ModelBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ κ : ℝ, 0 < κ → ∀ (B : ℝ) (N : ℕ),
    ∃ m xm : ℝ, 0 < m ∧ 2 ≤ xm ∧ ∀ x : ℝ, xm ≤ x →
      ∀ h ∈ moduli ν N κ x,
        m * Y0 N κ x * Real.log x ^ (-k κ) ≤ modelMass ν N B κ x h

def Model : Prop := SieveBody → Moduli.DyadicIn → Moduli.BandEst → ModelBody

/-- A prime in this scale; the residue is over the integers. -/
def ScaleGood (ν : ℤ) (N : ℕ) (κ x : ℝ) (h : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ -ν [ZMOD (h : ℤ)] ∧
    x < (p : ℝ) ∧ (p : ℝ) ≤ 2*x ∧ (h : ℝ) < (p : ℝ) ∧
    (p : ℝ) ≤ 4 * Y0 N κ x * (h : ℝ)

open Classical in
noncomputable def scaleExc (ν : ℤ) (N : ℕ) (κ x : ℝ) : Finset ℕ :=
  (moduli ν N κ x).filter fun h => ¬ ScaleGood ν N κ x h

/-- (iv): CofIn chooses N and its cofactor data inside this implication.
C,xs absorb all previous constants and x thresholds. -/
def ScaleBody : Prop :=
  ∀ ν : ℤ, ν ≠ 0 → ∀ A κ : ℝ, 0 < A → 0 < κ →
    ∃ N : ℕ, ∃ C xs : ℝ, 0 < C ∧ 2 ≤ xs ∧ ∀ x : ℝ, xs ≤ x →
      ((scaleExc ν N κ x).card : ℝ) ≤
        C * phi N κ x * Real.log x ^ (k κ - A - 2)

def OneScale : Prop := Moduli.CofIn → ModelBody → ScaleBody

/-- Dyadic covering with a cutoff and enough slack for u=h or u=2h. -/
def CoverBody : Prop :=
  ∀ (N : ℕ) (κ : ℝ), 0 < κ → ∀ x0 : ℝ,
    ∃ u0 : ℝ, 4 ≤ u0 ∧ ∀ u : ℝ, u0 ≤ u → ∃ j : ℕ,
      x0 ≤ (2 : ℝ)^j ∧
      phi N κ ((2 : ℝ)^j) / 2 < u ∧ u ≤ phi N κ ((2 : ℝ)^j) ∧
      (2 : ℝ)^j ≤ u^3 ∧
      8 * Y0 N κ ((2 : ℝ)^j) ≤ Real.exp (Real.log (u/2) ^ κ)

/-- (v): covering and the finite count, including the parity repair.
ModuliBody's single H0 absorbs the scale cutoff and all small h. -/
def Covering : Prop := CoverBody ∧ (ScaleBody → Moduli.ModuliBody)

end ModuliPlan
