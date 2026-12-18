import ArcL2Targets

/-!
# Pins of ArcL2, step 1 (the paper lines 214, 821-826, 1055). Statements only; no proofs.

Imports the frozen `ArcL2Targets` and through it `ArcL2Defs` (`ArcsAL.sPart`, `rPart`, `Adm`, `Mal`, `Nbe`),
`MsTargets`, `MsDefs` (`ArcsMS.RZ`), `ZsTargets`, `ZsDefs`, `MvTargets` and `MvDefs` (`ArcsMV.dpoly`).
Every declaration below is a closed `Prop` definition; none is assumed. `Pins` is their conjunction.
Declarations marked (added) are not in the module's list for step 1.

* line 214: `Z = exp(L^{1-κ})`, `U = x^{1/5}`; line 821-826: `m = s(m) r(m)`, admissibility;
 line 1055: `M_α^{(s_0)}` and `N_β`.
-/

namespace ArcsALPins

open ArcsAL

/-- `s(n) r(n) = n` for every real `Z` and every natural `n`, `n = 0` included. -/
def SRProd : Prop := ∀ (Z : ℝ) (n : ℕ), sPart Z n * rPart Z n = n

/-- `R_Z(r(n)) = 1`: every prime factor of `r(n)` exceeds `Z`, for every real `Z` and every natural `n`,
`n = 0` included. -/
def RoughR : Prop := ∀ (Z : ℝ) (n : ℕ), ArcsMS.RZ Z (rPart Z n) = 1

/-- (added) `s(n)` is `Z`-smooth: every prime factor of `sPart Z n` is at most `Z`. With `SRProd` and `RoughR`
this determines `s(n)` and `r(n)` for `n ≥ 1`. -/
def SmoothS : Prop := ∀ (Z : ℝ) (n : ℕ), ∀ p ∈ (sPart Z n).primeFactors, (p : ℝ) ≤ Z

/-- (added) `n = 0`: `sPart Z 0 = 1` (empty product), `rPart Z 0 = 0`, and `RZ Z 0 = 1` (vacuous). -/
def AtZero : Prop := ∀ Z : ℝ, sPart Z 0 = 1 ∧ rPart Z 0 = 0 ∧ ArcsMS.RZ Z 0 = 1

/-- Values. The first five are the module's (`p = Z` is smooth, so `RZ 5 5 = 0`); (added) `sPart 2 12 = 4`,
`rPart 2 12 = 3` (the full prime power `2^2` is taken). -/
def Values : Prop :=
  sPart 5 10 = 10 ∧ rPart 5 10 = 1 ∧ sPart 3 15 = 3 ∧ rPart 3 15 = 5 ∧ ArcsMS.RZ 5 5 = 0 ∧
    sPart 2 12 = 4 ∧ rPart 2 12 = 3

/-- `AdmConj`: the conjugate of an admissible coefficient is admissible (with `-v` and `conj ∘ g0`). -/
def AdmConj : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), 0 < M → Adm x κ M α → Adm x κ M (fun m : ℤ => starRingEnd ℂ (α m))

/-- (added) An admissible `α` is supported in `(M, 2M]` and bounded by `1`. -/
def AdmSize : Prop :=
  ∀ (x κ M : ℝ) (α : ℤ → ℂ), Adm x κ M α →
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧ (∀ m : ℤ, ‖α m‖ ≤ 1)

/-- `Nbe N q χ β t = N^{-1} dpoly ⌊2N⌋ (k ↦ β_k χ(k)) t`. -/
def NbeDef : Prop :=
  ∀ (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ),
    Nbe N q χ β t = ((N : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t

/-- One-term value of `Mal`: `α` supported on one `m0 ∈ [1, 2M]` with `s0 ∣ m0`, `(m0/s0, q) = 1`. -/
def MalOne : Prop :=
  ∀ (M : ℝ) (q s0 m0 : ℕ) (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
    1 ≤ m0 → (m0 : ℝ) ≤ 2 * M → s0 ∣ m0 → Nat.Coprime (m0 / s0) q →
      Mal M q s0 χ (fun m : ℤ => if m = (m0 : ℤ) then c else 0) t =
        ((M : ℂ))⁻¹ * (c * χ ((m0 / s0 : ℕ) : ZMod q) * (m0 : ℂ) ^ ((t : ℂ) * Complex.I))

/-- (added) `Mal` of a one-term `α` at `m0` vanishes when `s0 ∤ m0`. -/
def MalOff : Prop :=
  ∀ (M : ℝ) (q s0 m0 : ℕ) (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
    ¬ s0 ∣ m0 → Mal M q s0 χ (fun m : ℤ => if m = (m0 : ℤ) then c else 0) t = 0

/-- One-term value of `Nbe`: `β` supported on one `k0 ∈ [1, 2N]`. -/
def NbeOne : Prop :=
  ∀ (N : ℝ) (q k0 : ℕ) (χ : DirichletCharacter ℂ q) (c : ℂ) (t : ℝ),
    1 ≤ k0 → (k0 : ℝ) ≤ 2 * N →
      Nbe N q χ (fun k : ℤ => if k = (k0 : ℤ) then c else 0) t =
        ((N : ℂ))⁻¹ * (c * χ (k0 : ZMod q) * (k0 : ℂ) ^ ((t : ℂ) * Complex.I))

/-- `Mal = 0` when `s0 > 2M`. -/
def MalBig : Prop :=
  ∀ (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ),
    2 * M < (s0 : ℝ) → Mal M q s0 χ α t = 0

/-- (added) For `q = s0 = 1` the guard and the character are trivial: `Mal = M^{-1} dpoly ⌊2M⌋ α t`. -/
def MalTriv : Prop :=
  ∀ (M : ℝ) (χ : DirichletCharacter ℂ 1) (α : ℤ → ℂ) (t : ℝ),
    Mal M 1 1 χ α t = ((M : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * M⌋₊ (fun m : ℕ => α m) t

/-- The pins of step 1. -/
def Pins : Prop :=
  SRProd ∧ RoughR ∧ SmoothS ∧ AtZero ∧ Values ∧ AdmConj ∧ AdmSize ∧ NbeDef ∧ MalOne ∧ MalOff ∧
    NbeOne ∧ MalBig ∧ MalTriv

end ArcsALPins
