import MsTargets
import ZsTargets

/-!
# eq:mvmaj and the reduced eq:arcL2 (ArcL2; the paper lines 1062-1066, 1075-1081). Definitions.

Imports the frozen `MsTargets` (namespace `ArcsMS`: `RZ`, `MellinBody`; through it `MsDefs`) and `ZsTargets`
(namespace `ArcsZS`: `ZBody`, `S2Body`; through it `ZsDefs`, `MvTargets`, `MvDefs`: `ArcsMV.dpoly`,
`ArcsMV.Ps`, `ArcsMV.MV`). Only definitions; no proofs.

With `L = log x`, `Z = exp(L^{1-κ})` and `U = x^{1/5}` (line 214; `Z` as in `ArcsMS.MellinBody`):

* `sPart Z n`: the `Z`-smooth part `s(n) = ∏_{p ∣ n, p ≤ Z} p^{v_p(n)}` (line 821); `rPart Z n = n / sPart Z n`,
 the rough part `r(n)`. A prime `p = Z` is smooth, so `r(n)` has only primes `> Z`, as `ArcsMS.RZ` requires.
* `Adm x κ M α`: `α` is admissible (lines 821-826): on a subinterval `(M1, M2]` of `(M, 2M]`,
 `α_m = m^{iv} g0(s(m)) μ(r(m)) 1_{r(m) > U}` for some `|v| ≤ x` and `g0 : ℕ → 𝔻`, and `α_m = 0` otherwise.
 Every integer subinterval of `(M, 2M]` is of the form `(M1, M2]`. `α : ℤ → ℂ`, as in `EngineHead.QMaj`.
* `Mal M q s0 χ α t = M^{-1} ∑_{s0 ∣ m, (m/s0, q) = 1} α_m χ(m/s0) m^{it}` (line 1055, `M_α^{(s_0)}`), written
 as `M^{-1} dpoly ⌊2M⌋ c t` with the frozen `ArcsMV.dpoly`.
* `Nbe N q χ β t = N^{-1} ∑_k β_k χ(k) k^{it}` (line 1055, `N_β`; `N` is the paper's `N'`), written as
 `N^{-1} dpoly ⌊2N⌋ (k ↦ β_k χ(k)) t`, the polynomial of `ArcsZS.S2Body` with the character absorbed in `β`.
-/

namespace ArcsAL

open Complex

/-- The `Z`-smooth part `s(n) = ∏_{p ∣ n, p ≤ Z} p^{v_p(n)}`. `sPart Z 0 = 1`. -/
noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p

/-- The rough part `r(n) = n / s(n)`. -/
noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n

/-- Admissible coefficients (lines 821-826), with `Z = exp((log x)^{1-κ})` and `U = x^{1/5}`. -/
def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0

/-- `M_α^{(s_0)}(t) = M^{-1} ∑_{s0 ∣ m, (m/s0, q) = 1} α_m χ(m/s0) m^{it}` (line 1055). -/
noncomputable def Mal (M : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((M : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * M⌋₊
    (fun m : ℕ => if s0 ∣ m ∧ Nat.Coprime (m / s0) q then α m * χ (m / s0 : ℕ) else 0) t

/-- `N_β(t) = N^{-1} ∑_k β_k χ(k) k^{it}` (line 1055). -/
noncomputable def Nbe (N : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β : ℤ → ℂ) (t : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χ k) t

end ArcsAL
