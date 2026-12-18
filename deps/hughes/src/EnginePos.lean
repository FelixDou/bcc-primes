import EngineDefs

/-!
# Frozen target P of EngineDet: lem:positions (the paper lines 904-924)

Imports the frozen `EngineDefs` (n16) by name and defines nothing that it defines. Statements only.

`Hyp ν u c v d` : the hypotheses of the goal on `ν, u, c, v, d`: `ν ≠ 0`, `1 ≤ u`, `1 ≤ v`, `0 ≤ c < u` and
`u d - c v = 1` (line 904: `P = (u,v)` with coprime `u, v ≥ 1`, `g = (u c; v d) ∈ SL_2(ℤ)`, `0 ≤ c < u`).
`BodyI` … `BodyV` : parts (i)-(v) of lem:positions at fixed `ν, u, c, v, d`, as the goal states them;
`τ = Count.tau (ν c / u)`, the paper's `τ(z) = z_1 - ν r z_2` with `r = c/u`.
`PartI` … `PartIV` : `∀ ν u c v d, Hyp → Body`, frozen separately so that they can be proved in parallel.
`P1` : `∀ ν u c v d, Hyp → (i) ∧ (ii) ∧ (iii) ∧ (iv)`, the goal's P1 in its quantifier order.
`P2` : `∀ ν u c v d, Hyp → (v)`.
`PNonVac` : the goal's witness (`ν = 2`, `g = (3 1; 2 1)`, `z = e_1`, `z' = (1,1)`, `η = ψ_1 = 1`, `d_0 = Dd = 1`,
`a = 1`, `b = 2`) satisfies every hypothesis, and both kernels are nonzero there.
-/

namespace EnginePos

open Reg Count Dirty Matrix Engine

/-- The hypotheses on `ν, u, c, v, d` (line 904 and its completion). -/
def Hyp (ν u c v d : ℤ) : Prop := ν ≠ 0 ∧ 1 ≤ u ∧ 1 ≤ v ∧ 0 ≤ c ∧ c < u ∧ u * d - c * v = 1

/-- (i): `gE` maps `𝒞` into the primitive `Q` with `ν ∣ det(P,Q)`, is injective, is onto them, and
for `z ∈ 𝒞` and primitive `Q`, `ν ∣ det(gEz, Q)` iff `Q ∈ gE 𝒞`. -/
def BodyI (ν u c v d : ℤ) : Prop :=
  (∀ z : Vec, Cnu ν z → Primitive (gE ν u c v d z) ∧ ν ∣ det (u, v) (gE ν u c v d z)) ∧
  Function.Injective (gE ν u c v d) ∧
  (∀ Q : Vec, Primitive Q → ν ∣ det (u, v) Q → ∃ z : Vec, Cnu ν z ∧ gE ν u c v d z = Q) ∧
  (∀ z Q : Vec, Cnu ν z → Primitive Q →
    (ν ∣ det (gE ν u c v d z) Q ↔ ∃ z' : Vec, Cnu ν z' ∧ gE ν u c v d z' = Q))

/-- (ii): `det(gEz, gEz') = -ν det(z,z')`, and as reals `(gEz)_1 = u τ(z)`,
`(gEz)_2 = v τ(z) - ν z_2 / u`. -/
def BodyII (ν u c v d : ℤ) : Prop :=
  (∀ z z' : Vec, det (gE ν u c v d z) (gE ν u c v d z') = -ν * det z z') ∧
  (∀ z : Vec,
    ((gE ν u c v d z).1 : ℝ) = (u : ℝ) * tau ((ν : ℝ) * c / u) z ∧
    ((gE ν u c v d z).2 : ℝ) = (v : ℝ) * tau ((ν : ℝ) * c / u) z - (ν : ℝ) * z.2 / u)

/-- (iii): for `z ∈ 𝒞` with `(gEz)_1 > 0` and `det(z,w) = 1`, every `c_Q, d_Q` with
`Q_1 d_Q - Q_2 c_Q = 1` (`Q = gEz`) has `-ν c_Q / Q_1 - τ(w)/τ(z) ∈ ℤ`; in particular (`z = e_1`,
`w = (0,1)`, `Q = P = (u,v)`) `r_P ≡ -ν c/u mod 1`. -/
def BodyIII (ν u c v d : ℤ) : Prop :=
  (∀ z w : Vec, Cnu ν z → 0 < (gE ν u c v d z).1 → det z w = 1 →
    ∀ cQ dQ : ℤ, (gE ν u c v d z).1 * dQ - (gE ν u c v d z).2 * cQ = 1 →
      ∃ m : ℤ, (-ν * cQ : ℝ) / (gE ν u c v d z).1 -
        tau ((ν : ℝ) * c / u) w / tau ((ν : ℝ) * c / u) z = m) ∧
  (∀ cQ dQ : ℤ, u * dQ - v * cQ = 1 → ∃ m : ℤ, (-ν * cQ : ℝ) / u - (-(ν : ℝ) * c / u) = m)

/-- (iv): for a prime `p ∤ ν` and primitive `z`, `p ∣ (gEz)_1` iff `[z]_p = ℓ_p(g)`; and every
`λ ∈ P^1(F_p)` is `ℓ_p(g_0)` for exactly `p(p-1)` matrices `g_0 ∈ SL_2(F_p)`.
(`Fact p.Prime` supplies `Fintype (ZMod p)`.) -/
def BodyIV (ν u c v d : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ ν →
    (∀ z : Vec, Primitive z → ((p : ℤ) ∣ (gE ν u c v d z).1 ↔ lineP p z = ellP p ν u c)) ∧
    (∀ lam : Option (ZMod p),
      (Finset.univ.filter (fun g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
        ellSL p ν g0 = lam)).card = p * (p - 1))

/-- (v), (eq:kernelnu): for `k` with the paper's comparison coefficient and `(Dd, ν) = 1`, the kernel
`Ψ_ν` and its two terms vanish at primitive `Q, Q'` unless `ν ∣ det(Q,Q')`; and at `gEz, gEz'` they are
the kernel `Ψ` and its two terms at `z, z'`. -/
def BodyV (ν u c v d : ℤ) : Prop :=
  ∀ (L A0 : ℝ) (k : Kern), k.cmp = cmpM1 L A0 k.Y →
  ∀ (Dd a b : ℕ), Int.gcd Dd ν = 1 →
    (∀ Q Q' : Vec, Primitive Q → Primitive Q' → ¬ ν ∣ det Q Q' →
      PsiRawNu k ν Q Q' Dd a b = 0 ∧ PsiCompNu k L A0 ν Q Q' Dd a b = 0 ∧
        PsiNu k L A0 ν Q Q' Dd a b = 0) ∧
    (∀ z z' : Vec, Primitive z → Primitive z' →
      Primitive (gE ν u c v d z) → Primitive (gE ν u c v d z') →
      PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') Dd a b = PsiRaw k z z' Dd a b ∧
      PsiCompNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') Dd a b = PsiComp k z z' Dd a b ∧
      PsiNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') Dd a b = Psi k z z' Dd a b)

def PartI : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyI ν u c v d
def PartII : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyII ν u c v d
def PartIII : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyIII ν u c v d
def PartIV : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyIV ν u c v d

/-- P1 = lem:positions (i)-(iv). -/
def P1 : Prop :=
  ∀ ν u c v d : ℤ, Hyp ν u c v d →
    BodyI ν u c v d ∧ BodyII ν u c v d ∧ BodyIII ν u c v d ∧ BodyIV ν u c v d

/-- P2 = lem:positions (v). -/
def P2 : Prop := ∀ ν u c v d : ℤ, Hyp ν u c v d → BodyV ν u c v d

/-- Non-vacuity of P: data satisfying every hypothesis of (i)-(v) at which `PsiRaw ≠ 0` (and so, by (v),
`PsiRawNu` at the images is nonzero too, which is also asserted). -/
def PNonVac : Prop :=
  ∃ (ν u c v d : ℤ) (z z' : Vec) (k : Kern) (L A0 : ℝ) (Dd a b : ℕ),
    Hyp ν u c v d ∧ Cnu ν z ∧ Cnu ν z' ∧
    Primitive (gE ν u c v d z) ∧ Primitive (gE ν u c v d z') ∧
    0 < (gE ν u c v d z).1 ∧ det z (0, 1) = 1 ∧ (∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ ν) ∧
    k.cmp = cmpM1 L A0 k.Y ∧ Int.gcd Dd ν = 1 ∧
    PsiRaw k z z' Dd a b ≠ 0 ∧
    PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') Dd a b ≠ 0

end EnginePos
