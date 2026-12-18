import CofPlan

/-!
# CofTIIDefs: shared definitions for the split of `CofPlan.TypeIITerm`

Imports the frozen `CofPlan` (sha256 18fd6324...) by name. Only definitions and one closed `Prop`, `DefPins`, that pins them on small values; no proofs.
Nothing of the frozen chain is redefined: `c3`, `bU`, `eR`, `Sfa`, `HypSum`, `cellA`, `cellB`, `BandHyp`, `WX`
are the frozen ones. `Z = Rough.Zc x κ = exp((log x)^(1-κ))`, `U = x^(1/5)`, `E = x^(1/100)`, `T = fa x`.

* `Gs x fa g0 S = g0(S/fa)` if `fa ∣ S` and `S/fa ≤ E`, else `0` (the smooth-part function of alpha).
* `Acf x κ G m = G(sPart Z m) bU(rPart Z m)` (alpha on `ℕ`), `Bcf x κ H k = eR(k)` if `τ(k) ≤ H`, else `0`.
* `aZ`, `bZ`: the same on `ℤ`, through `Int.toNat` (so `aZ x κ G m = Acf x κ G 0` for `m ≤ 0`).
* `dmask M f m = f m` if `M < m ≤ 2M`, else `0`.
* `c3H x κ H g0 n`: `c3 x κ g0 n` with the inner divisor sum cut to `τ(r(n)/d) ≤ H`.
* The dyadic grid: `gM x i = U 2^i`, `gq x fa = ⌈log(2 fa x / U^2)/log 2⌉₊ + 1`, `gR x fa` the pairs
 `(i, j) ∈ [0, gq)^2` with `T < 4 M_i M_j` and `M_i M_j < 2T`; `Hfa fa = (log(2 fa) + 3/5)/log 2 + 2`.
* `Gam γ h = γ(h.toNat)` for `h > 0`, else `0`: `γ` extended to `ℤ` by zero.
-/

namespace CofTII

open Dirty EngineEnd ArcsAL Finset

/-- `G(S) = g0(S/fa)` if `fa ∣ S` and `S/fa ≤ x^(1/100)`, else `0`. -/
noncomputable def Gs (x : ℝ) (fa : ℕ) (g0 : ℕ → ℂ) (S : ℕ) : ℂ :=
  if fa ∣ S ∧ ((S / fa : ℕ) : ℝ) ≤ x ^ (1 / 100 : ℝ) then g0 (S / fa) else 0

/-- Alpha on `ℕ`: `A(m) = G(sPart Z m) bU(rPart Z m)`, `Z = Rough.Zc x κ`. -/
noncomputable def Acf (x κ : ℝ) (G : ℕ → ℂ) (m : ℕ) : ℂ :=
  G (sPart (Rough.Zc x κ) m) * ((CofPlan.bU x κ (rPart (Rough.Zc x κ) m) : ℝ) : ℂ)

/-- Beta on `ℕ` with the divisor cut: `B(k) = eR(k)` if `τ(k) ≤ H`, else `0`. -/
noncomputable def Bcf (x κ H : ℝ) (k : ℕ) : ℂ :=
  if ((k.divisors.card : ℕ) : ℝ) ≤ H then ((CofPlan.eR x κ k : ℝ) : ℂ) else 0

/-- Alpha on `ℤ`: `aZ x κ G m = Acf x κ G m.toNat`. -/
noncomputable def aZ (x κ : ℝ) (G : ℕ → ℂ) (m : ℤ) : ℂ := Acf x κ G m.toNat

/-- Beta on `ℤ`: `bZ x κ H k = Bcf x κ H k.toNat`. -/
noncomputable def bZ (x κ H : ℝ) (k : ℤ) : ℂ := Bcf x κ H k.toNat

/-- The dyadic mask: `f m` if `M < m ≤ 2M`, else `0`. -/
noncomputable def dmask (M : ℝ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  if M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M then f m else 0

/-- `c3` with the inner sum cut to `τ(r(n)/d) ≤ H`:
`1_{s(n) ≤ E} g0(s(n)) ∑_{d ∣ r(n), τ(r(n)/d) ≤ H} bU(d) eR(r(n)/d)`. -/
noncomputable def c3H (x κ H : ℝ) (g0 : ℕ → ℂ) (n : ℕ) : ℂ :=
  if (sPart (Rough.Zc x κ) n : ℝ) ≤ x ^ (1 / 100 : ℝ) then
    g0 (sPart (Rough.Zc x κ) n) *
      (((∑ d ∈ (rPart (Rough.Zc x κ) n).divisors,
        if (((rPart (Rough.Zc x κ) n / d).divisors.card : ℕ) : ℝ) ≤ H then
          CofPlan.bU x κ d * CofPlan.eR x κ (rPart (Rough.Zc x κ) n / d) else 0) : ℝ) : ℂ)
  else 0

/-- The dyadic scales `M_i = x^(1/5) 2^i`. -/
noncomputable def gM (x : ℝ) (i : ℕ) : ℝ := x ^ (1 / 5 : ℝ) * (2 : ℝ) ^ i

/-- The number of scales, `⌈log(2 fa x / U^2)/log 2⌉₊ + 1`. -/
noncomputable def gq (x : ℝ) (fa : ℕ) : ℕ :=
  ⌈Real.log (2 * (fa : ℝ) * x / (x ^ (1 / 5 : ℝ)) ^ 2) / Real.log 2⌉₊ + 1

/-- The active blocks: `(i, j)` with `i, j < gq x fa`, `T < 4 M_i M_j` and `M_i M_j < 2T`, `T = fa x`. -/
noncomputable def gR (x : ℝ) (fa : ℕ) : Finset (ℕ × ℕ) :=
  ((range (gq x fa)) ×ˢ (range (gq x fa))).filter
    (fun ij => (fa : ℝ) * x < 4 * gM x ij.1 * gM x ij.2 ∧ gM x ij.1 * gM x ij.2 < 2 * ((fa : ℝ) * x))

/-- The block-count constant `(log(2 fa) + 3/5)/log 2 + 2`. -/
noncomputable def Hfa (fa : ℕ) : ℝ := (Real.log (2 * (fa : ℝ)) + 3 / 5) / Real.log 2 + 2

/-- `γ` extended to `ℤ` by zero: `γ(h.toNat)` for `h > 0`, else `0`. -/
noncomputable def Gam (γ : ℕ → ℂ) (h : ℤ) : ℂ := if 0 < h then γ h.toNat else 0

/-- Values pinning the definitions of `CofTIIDefs`. -/
def DefPins : Prop :=
  (∀ γ : ℕ → ℂ, Gam γ 0 = 0 ∧ Gam γ (-1) = 0 ∧ Gam γ 2 = γ 2) ∧
  (∀ f : ℤ → ℂ, dmask 1 f 1 = 0 ∧ dmask 1 f 2 = f 2 ∧ dmask 1 f 3 = 0) ∧
  (∀ g0 : ℕ → ℂ, Gs 1 2 g0 2 = g0 1 ∧ Gs 1 2 g0 3 = 0 ∧ Gs 1 2 g0 4 = 0) ∧
  gM 1 3 = 8 ∧ gq 1 1 = 2 ∧
  (∀ (x κ : ℝ) (G : ℕ → ℂ), aZ x κ G (-5) = Acf x κ G 0 ∧ aZ x κ G 7 = Acf x κ G 7) ∧
  (∀ (x κ H : ℝ), Bcf x κ H 0 = 0 ∧ bZ x κ H 1 = Bcf x κ H 1)

end CofTII
