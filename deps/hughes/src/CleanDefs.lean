import BoxDefs

/-!
# Frozen shared definitions for C3 of Clean (lem:clean, the paper lines 736-772)

Imports Box's frozen `BoxDefs` (sha256 7c28042d...), which imports Dirty's
`DirtyDefs` (760cc6d8...), `DirtyGen` (dffee1ae...), `CountDefs` (fa53b88b...) and Core's
`RegDefs` (cb2fcd4e...), all byte-identical. Only definitions and closed pins; no proofs.

* `Nmat D AAA` : the matrix on all states of line 742,
 `N(s,t) = AAA(s,t) ∏_{q ∈ G \ G'} n_q^{-1/2} ∏_{q ∈ G' \ G} n_q^{-1/2}` (`n_q = q + 1`). For joined
 `s, t` the two products are `∏_i ((a_i+1)(b_i+1))^{-1/2}`, so for the paper's `AAA` this is the matrix
 `(J+1)^{-K} √(m(a)m(b)) 1_good 1_good Ψ` of line 742.
* `IsShared D H` : `H` meets every band in exactly `J` sites (a possible `G ∩ G'` of joined states).
* `Above D H` : the states `s = (z, G)` with `H ⊆ G` (for a shared `H`: `G = H ∪ {b_1, …, b_K}`).
* `TH D AAA H` : the block of the paper's `T` at the shared entries `H` (line 747), in unordered form:
 `(J+1)^K N(s,t)` when `G ∩ G' = H`, and `0` otherwise. (The paper's ordered lists and isometry `U`
 reach the same blocks: the `J!^K` orderings of the shared entries cancel.)
* `Tenl X k H` : the paper's `T^enl` at `H` (line 747): the entries of `TH` with the requirement
 `a_i ≠ b_i` (i.e. `G ∩ G' = H`) dropped, `D = ∏ H`, `a = ∏ (G' \ H)`, `b = ∏ (G \ H)`.
* `boxR A A'` : the box `{k ∈ ℤ² : |k_1| ≤ A, |k_2| ≤ A'}` of (eq:box).
* `E0 k A A' ε W` : the operator `E_0` of line 760 on `boxR A A' × W`, `W` a finite set of integers, with
 the raw-minus-comparison bracket of (eq:kernel) in place of the integral over `T \ M_1`.
* `PsiRep ψ g G0 G1` : the representation of `ψ_1` (the hypothesis of C1).
* `Ct`, `Cone`, `Cschur`, `Cclean` : the explicit constants of the C3 chain.
-/

namespace Clean

open Reg Matrix

/-- The matrix on all states (line 742): `N(s,t) = AAA(s,t) ∏_{q ∈ G\G'} ⟨l|0⟩ ∏_{q ∈ G'\G} ⟨l|0⟩`,
`⟨l|0⟩ = n_q^{-1/2}` (`Reg.ov`). -/
noncomputable def Nmat (D : Setup) (AAA : Matrix (State D) (State D) ℂ) :
    Matrix (State D) (State D) ℂ := fun s t =>
  AAA s t * (∏ p ∈ grp s \ grp t, ov D p) * (∏ p ∈ grp t \ grp s, ov D p)

/-- `H` meets every band in exactly `J` sites (lines 661, 747): the shared entries of a joined pair. -/
def IsShared (D : Setup) (H : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (H.filter (fun p => D.band p = i)).card = D.J

/-- The states `(z, G)` with `H ⊆ G`. -/
abbrev Above (D : Setup) (H : Finset D.S) : Type := {s : State D // H ⊆ grp s}

/-- The block of `T` at the shared entries `H` (line 747), unordered form:
`(J+1)^K N(s,t)` if `G ∩ G' = H`, else `0`. -/
noncomputable def TH (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (H : Finset D.S) :
    Matrix (Above D H) (Above D H) ℂ := fun s t =>
  if grp s.1 ∩ grp t.1 = H then ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s.1 t.1 else 0

/-- The product of the primes of a set of sites. -/
noncomputable def prodS (X : Dirty.Data) (A : Finset (Dirty.setup X).S) : ℕ :=
  ∏ q ∈ A, Dirty.val (X := X) q

open Classical in
/-- `T^enl` at the shared entries `H` (line 747): for `s = (z,G) ⊇ H` and `t = (z',G') ⊇ H`,
`1_good(s) 1_good(t) ∏_i V_i^{-1} ∏_{q ∈ G\H} n_q^{-1/2} ∏_{q ∈ G'\H} n_q^{-1/2} Ψ(z, z'; ∏H, ∏(G'\H), ∏(G\H))`,
without the requirement `G ∩ G' = H` (the paper's `a_i ≠ b_i`). -/
noncomputable def Tenl (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) :
    Matrix (Above (Dirty.setup X) H) (Above (Dirty.setup X) H) ℂ := fun s t =>
  (if Dirty.Good X k s.1 ∧ Dirty.Good X k t.1 then 1 else 0) *
    ((∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ : ℝ) : ℂ) *
    (∏ p ∈ grp s.1 \ H, ov (Dirty.setup X) p) * (∏ p ∈ grp t.1 \ H, ov (Dirty.setup X) p) *
    Dirty.Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H)) (prodS X (grp s.1 \ H))

/-- The box `R = {k ∈ ℤ² : |k_1| ≤ A, |k_2| ≤ A'}` of (eq:box); empty if `A < 0` or `A' < 0`. -/
noncomputable def boxR (A A' : ℝ) : Finset Count.Vec :=
  Finset.Icc (-⌊A⌋) ⌊A⌋ ×ˢ Finset.Icc (-⌊A'⌋) ⌊A'⌋

/-- `E_0` of line 760 on `R × W`, entry from `(l, a)` to `(κ, b)`:
`Y^{-1} ψ_1(ε det(κ,l)/Y) (1_{n = 0} - cmp n)` with `n = ε det(κ,l) - b + a`. For the paper's
`cmp = cmpM1`, `1_{n=0} - cmp n = ∫_{[0,1) \ M_1} e(θ n) dθ`. At `Y = 0` every entry is `0` (pinned). -/
noncomputable def E0 (k : Dirty.Kern) (A A' : ℝ) (ε : ℤ) (W : Finset ℤ) :
    Matrix (boxR A A' × W) (boxR A A' × W) ℂ := fun x y =>
  ((k.Y⁻¹ * k.ψ1 (((ε * Count.det x.1.1 y.1.1 : ℤ) : ℝ) / k.Y) : ℝ) : ℂ) *
    ((if ε * Count.det x.1.1 y.1.1 - x.2.1 + y.2.1 = 0 then 1 else 0) -
      k.cmp (ε * Count.det x.1.1 y.1.1 - x.2.1 + y.2.1))

/-- The representation of `ψ_1` (the hypothesis of C1): `g` is integrable,
`ψ_1(s) = ∫ g(v) e(vs) dv` for every real `s` (`e(x) = exp(2πix)`), `∫ |g| ≤ G_0`, and
`∫_{|v| > V} |g| ≤ G_1 / V` for every `V > 0`. -/
def PsiRep (ψ : ℝ → ℝ) (g : ℝ → ℂ) (G0 G1 : ℝ) : Prop :=
  MeasureTheory.Integrable g ∧
  (∀ s : ℝ, ((ψ s : ℝ) : ℂ) =
    ∫ v : ℝ, g v * Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ))) ∧
  (∫ v : ℝ, ‖g v‖) ≤ G0 ∧
  (∀ V : ℝ, 0 < V → (∫ v in {v : ℝ | V < |v|}, ‖g v‖) ≤ G1 / V)

/-- The strip constant: for `ψ_1` vanishing outside `[-T_0, T_0]`, the positions of an interacting pair of
intervals of `z_2/τ(z)` of length `(512|T_0|+1) d_0 Y` lie within `Ct T_0 · Y` of a chosen `z_*` in the
coordinate `det(z_*, z)/D`. -/
noncomputable def Ct (T0 : ℝ) : ℝ := 512 * (512 * |T0| + 1)

/-- The box constant fed to the Fourier core: `C_b = Box.boxConstant (Ct T_0) = 4 (Ct T_0 + 16)^2`. -/
noncomputable def Cb (T0 : ℝ) : ℝ := Box.boxConstant (Ct T0)

/-- The constant of the Fourier core consumed by C3 (dominates the candidate `160 (C_b+1) G_0 + 18 C_b G_1`
recorded on n1 for C1, for `C_b, G_0, G_1 ≥ 0`). -/
noncomputable def Cone (Cb G0 G1 : ℝ) : ℝ := 1000 * (Cb + 1) * (G0 + G1)

/-- The constant of the Schur bound for `T^enl - T` (line 771). -/
noncomputable def Cschur (K : ℕ) (v0 ηm ψm T0 : ℝ) : ℝ :=
  64 * (K : ℝ) * (2 * |T0| + 1) * ηm ^ 2 * ψm * v0⁻¹

/-- The constant of C3: `3 η_m² v_0^{-K} Cone (Cb T_0) G_0 G_1 + Cschur K v_0 η_m ψ_m T_0`. It depends only
on `K, v_0, η_m, ψ_m, T_0, G_0, G_1`. -/
noncomputable def Cclean (K : ℕ) (v0 ηm ψm T0 G0 G1 : ℝ) : ℝ :=
  3 * ηm ^ 2 * (v0⁻¹) ^ K * Cone (Cb T0) G0 G1 + Cschur K v0 ηm ψm T0

/-- A `Kern` for the `E0` pins: `Y = 2`, `ψ_1 = 1`, `cmp n = n`. -/
noncomputable def pinKern : Dirty.Kern where
  Y := 2
  d0 := 1
  η := fun _ => 1
  ψ1 := fun _ => 1
  cmp := fun n => (n : ℂ)

/-- The same with `Y = 0`. -/
noncomputable def pinKern0 : Dirty.Kern where
  Y := 0
  d0 := 1
  η := fun _ => 1
  ψ1 := fun _ => 1
  cmp := fun n => (n : ℂ)

/-- Pins.
(a) `Nmat` on `Reg.tiny` (`n_p = 3`): the factor is `1/3` when `G ≠ G'` and `1` when `G = G'`;
(b) `IsShared` on `Reg.tiny` (`J = 0`): only `∅`; every state lies above `∅`;
(c) `TH` on `Reg.tiny` at `H = ∅`: `N(s,t)` if `G ∩ G' = ∅`, else `0` (`(J+1)^K = 1`);
(d) `Tenl` equals `TH` of the paper's `AAA` on the pairs with `G ∩ G' = H`, for every shared `H`, and
 vanishes when `D = ∏ H` is outside `[d_0, 2 d_0)`;
(e) `boxR`: membership for all real sizes; `boxR 1 (3/2)` has 9 points, `boxR (-1/2) 5` none;
(f) `E0` at three entries, its sign `ε`, and `Y = 0`;
(g) `PsiRep` holds for `ψ = 0, g = 0` and fails for `ψ = 1, g = 0`;
(h) the constants at sample values. -/
def DefsPins : Prop :=
  (∀ (AAA : Matrix (State tiny) (State tiny) ℂ) (s t : State tiny),
    Nmat tiny AAA s t = if grp s = grp t then AAA s t else AAA s t * (1 / 3)) ∧
  (∀ H : Finset tiny.S, IsShared tiny H ↔ H = ∅) ∧
  Fintype.card (Above tiny ∅) = 4 ∧
  (∀ (AAA : Matrix (State tiny) (State tiny) ℂ) (s t : Above tiny ∅),
    TH tiny AAA ∅ s t = if grp s.1 ∩ grp t.1 = ∅ then Nmat tiny AAA s.1 t.1 else 0) ∧
  (∀ (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) (s t : Above (Dirty.setup X) H),
    IsShared (Dirty.setup X) H → grp s.1 ∩ grp t.1 = H →
      Tenl X k H s t =
        TH (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) H s t) ∧
  (∀ (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) (s t : Above (Dirty.setup X) H),
    ¬ (k.d0 ≤ (prodS X H : ℝ) ∧ (prodS X H : ℝ) < 2 * k.d0) → Tenl X k H s t = 0) ∧
  (∀ (A A' : ℝ) (κ : Count.Vec), κ ∈ boxR A A' ↔ |(κ.1 : ℝ)| ≤ A ∧ |(κ.2 : ℝ)| ≤ A') ∧
  (boxR 1 (3 / 2)).card = 9 ∧ (boxR (-1 / 2) 5).card = 0 ∧
  (∀ (x y : boxR 1 1 × ({0, 3} : Finset ℤ)),
    x.1.1 = (1, 0) → y.1.1 = (0, 1) → x.2.1 = 0 → y.2.1 = 0 →
      E0 pinKern 1 1 1 {0, 3} x y = -(1 / 2 : ℂ) ∧ E0 pinKern 1 1 (-1) {0, 3} x y = 1 / 2) ∧
  (∀ (x y : boxR 1 1 × ({0, 3} : Finset ℤ)),
    x.1.1 = (1, 0) → y.1.1 = (0, 1) → x.2.1 = 3 → y.2.1 = 0 →
      E0 pinKern 1 1 1 {0, 3} x y = 1) ∧
  (∀ (x y : boxR 1 1 × ({0, 3} : Finset ℤ)), E0 pinKern0 1 1 1 {0, 3} x y = 0) ∧
  PsiRep (fun _ => 0) (fun _ => 0) 0 0 ∧
  (∀ G0 G1 : ℝ, ¬ PsiRep (fun _ => 1) (fun _ => 0) G0 G1) ∧
  Ct 0 = 512 ∧ Ct (-1) = 262656 ∧ Cb 0 = 1115136 ∧ Cone 1 2 3 = 10000 ∧
  Cschur 2 (1 / 2) 1 1 1 = 768 ∧ Cschur 0 1 1 1 0 = 0 ∧
  Cclean 0 1 1 1 0 0 0 = 0 ∧ Cclean 1 (1 / 2) 1 1 0 1 0 = 6 * (1000 * 1115137) + 128

end Clean
