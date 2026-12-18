import RegRoot245
import RegVacuumProof
import RegNormProof249
import RegSubmultProof
import RegSplitProof
import RegRaiseProof
import RegLiftNormProof
import RegLiftProof
import RegGradingProof
import RegLines250
import RegCard250
import RegNu250
import RegBands250

/-!
Outside audit of T2 and T3 of Core (the paper head 306c6a03, lines 638-731).

Part 1 composes the whole chain outside the gate from the module's proof terms.
Part 2 puts the paper's own data into the module's abstract `Setup`:
* the bands of line 640, `P_i = {p prime : e^{w_i} < p ≤ e^{c w_i}}`;
* the lines `[z]_p ∈ P^1(F_p)` of line 667, Mathlib's projectivization of `(ZMod p)^2`;
* primitive positions with `e_1` (line 650);
* `V_i = ∑_{p ∈ P_i} 1/p` (line 640).

It then derives the T3 bound for every matrix `AAA` with the support that (eq:A), (eq:kernel) and
line 661 give the paper's matrix: zero off joined pairs, and zero unless
`D = ∏_{q ∈ G ∩ G'} q` divides `det(z, z')`. Every hypothesis of `Reg.Root` is discharged from these
facts. None is assumed.
-/

open Matrix

namespace AuditT23
open Reg

/-! ## 1. The chain, composed outside the gate -/

theorem vacuumIdentity : VacuumIdentity := Reg.Vacuum.identity
theorem vacuumNorm : VacuumNorm := Reg.Norm249.vacuumNorm
theorem split : Split := Reg.split_proof
theorem raise : Raise := Reg.raise_proof
theorem lift : Lift := Reg.lift_main
theorem liftGrading : LiftGrading := Reg.grading_main
theorem submult : Submult := Reg.submult_proof split raise
theorem liftNorm : LiftNorm := Reg.liftnorm_main lift liftGrading
theorem root : Root := Reg.root_of vacuumIdentity vacuumNorm submult liftNorm

theorem facts : RegFacts.LinesFact ∧ RegFacts.CardFact ∧ RegFacts.NuFact ∧ RegFacts.BandsFact :=
  ⟨RegFacts.lines250, RegFacts.card250, RegFacts.nu250, RegFacts.bands250⟩

/-! ## 2. The paper's data inside `Setup` -/

/-- A band of line 640: the primes `p` with `e^w < p ≤ e^{c w}`. -/
noncomputable def bandSet (c w : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (Real.exp (c * w)) + 1)).filter
    (fun p => p.Prime ∧ Real.exp w < p ∧ (p : ℝ) ≤ Real.exp (c * w))

lemma mem_bandSet {c w : ℝ} {p : ℕ} :
    p ∈ bandSet c w ↔ p.Prime ∧ Real.exp w < p ∧ (p : ℝ) ≤ Real.exp (c * w) := by
  simp only [bandSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2), h⟩⟩

/-- The parameters of line 640 and the positions of line 650 that the register argument uses. The
paper has `c ≥ 2` and `w_1 ≥ log f ≥ log L > 0`, so the two inequalities below are weaker. -/
structure Params where
  K : ℕ
  J : ℕ
  c : ℝ
  w : Fin K → ℝ
  hc : 1 ≤ c
  hw : ∀ i, 0 < w i
  hstep : ∀ i j : Fin K, i.val + 1 = j.val → c * w i < w j
  Zz : Finset (Fin 2 → ℤ)
  prim : ∀ z ∈ Zz, IsCoprime (z 0) (z 1)
  e1 : (![1, 0] : Fin 2 → ℤ) ∈ Zz

variable (P : Params)

/-- The band primes `⋃_i P_i`. -/
noncomputable def U : Finset ℕ := Finset.univ.biUnion (fun i => bandSet P.c (P.w i))

/-- The sites: the band primes. -/
abbrev Sites : Type := {p : ℕ // p ∈ U P}

lemma site_mem (p : Sites P) : ∃ i, p.1 ∈ bandSet P.c (P.w i) := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp p.2
  exact ⟨i, hi⟩

lemma site_prime (p : Sites P) : p.1.Prime := (mem_bandSet.mp (site_mem P p).choose_spec).1

instance (p : Sites P) : Fact p.1.Prime := ⟨site_prime P p⟩

/-- The band of a site. -/
noncomputable def bandOf (p : Sites P) : Fin P.K := (site_mem P p).choose

lemma bands_disjoint {i j : Fin P.K} {x : ℕ} (hi : x ∈ bandSet P.c (P.w i))
    (hj : x ∈ bandSet P.c (P.w j)) : i = j := by
  by_contra hne
  have hi' := mem_bandSet.mp hi
  have hj' := mem_bandSet.mp hj
  exact RegFacts.bands250 P.K P.c P.w P.hc P.hw P.hstep i j hne x
    ⟨⟨hi'.2.1, hi'.2.2⟩, ⟨hj'.2.1, hj'.2.2⟩⟩

lemma bandOf_eq_iff (p : Sites P) (i : Fin P.K) :
    bandOf P p = i ↔ p.1 ∈ bandSet P.c (P.w i) := by
  constructor
  · rintro rfl
    exact (site_mem P p).choose_spec
  · intro h
    exact bands_disjoint P (site_mem P p).choose_spec h

/-- The lines at `p`: `P^1(F_p)` (line 667). -/
abbrev Line (p : Sites P) : Type := Projectivization (ZMod p.1) (Fin 2 → ZMod p.1)

/-- `[z]_p` for a primitive `z` (line 667). -/
noncomputable def lineOf (z : {z // z ∈ P.Zz}) (p : Sites P) : Line P p :=
  Projectivization.mk (ZMod p.1) (fun i => ((z.1 i : ℤ) : ZMod p.1))
    (RegFacts.primitive_mod_nonzero250 p.1 z.1 (P.prim z.1 z.2))

/-- `V_i = ∑_{p ∈ P_i} 1/p` (line 640). -/
noncomputable def Vband (i : Fin P.K) : ℝ := ∑ p ∈ bandSet P.c (P.w i), (1 / (p : ℝ))

/-- The paper's data as a `Setup`. -/
noncomputable def paperSetup : Setup where
  K := P.K
  J := P.J
  S := Sites P
  band := bandOf P
  L := Line P
  fL := fun _ => Fintype.ofFinite _
  dL := fun _ => Classical.decEq _
  neL := fun p => ⟨lineOf P ⟨![1, 0], P.e1⟩ p⟩
  Pos := {z // z ∈ P.Zz}
  root := ⟨![1, 0], P.e1⟩
  line := lineOf P
  V := Vband P

/-- `det(z, z')` (line 644). -/
def det (z z' : Fin 2 → ℤ) : ℤ := z 0 * z' 1 - z 1 * z' 0

/-- Where the paper's `AAA` can be nonzero, read off (eq:A) (line 663-665), (eq:kernel) (line 644-646)
and line 661: on joined states only, and only if `D = ∏_{q ∈ G ∩ G'} q` divides `det(z, z')`. -/
def PaperSupport (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ) : Prop :=
  ∀ s t, AAA s t ≠ 0 →
    Joined (paperSetup P) s t ∧
      (∏ q ∈ grp s ∩ grp t, (((q : Sites P)).1 : ℤ)) ∣ det (pos s).1 (pos t).1

/-- The support condition does not force `AAA = 0`: joined states at one position always pass. -/
lemma paperSupport_same_position (s t : State (paperSetup P)) (h : pos s = pos t) :
    (∏ q ∈ grp s ∩ grp t, (((q : Sites P)).1 : ℤ)) ∣ det (pos s).1 (pos t).1 := by
  rw [h]
  have : det (pos t).1 (pos t).1 = 0 := by unfold det; ring
  rw [this]
  exact dvd_zero _

/-- `LinesAgree` for the paper's data, from `LinesFact` (line 701). -/
theorem linesAgree (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ)
    (hA : PaperSupport P AAA) : LinesAgree (paperSetup P) AAA := by
  intro s t hst p hp
  obtain ⟨-, hd⟩ := hA s t hst
  have hprime : Fact (Nat.Prime (p : Sites P).1) := ⟨site_prime P p⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (Sites P), G = grp s ∩ grp t := ⟨_, rfl⟩
  let e : Sites P ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hQ : ∀ q ∈ G.map e, q.Prime := by
    intro q hq
    obtain ⟨q', -, rfl⟩ := Finset.mem_map.mp hq
    exact site_prime P q'
  have hd' : (∏ q ∈ G.map e, (q : ℤ)) ∣
      (pos s).1 0 * (pos t).1 1 - (pos s).1 1 * (pos t).1 0 := by
    rw [Finset.prod_map]
    subst hG
    exact hd
  have hpQ : (p : Sites P).1 ∈ G.map e := by
    subst hG
    exact Finset.mem_map_of_mem e hp
  obtain ⟨_hz, _hz', hline⟩ := @RegFacts.lines250 (G.map e) hQ (pos s).1 (pos t).1
    (P.prim _ (pos s).2) (P.prim _ (pos t).2) hd' (p : Sites P).1 hpQ hprime
  exact hline

/-- `n_p = p + 1`, from `CardFact` (line 685). -/
lemma n_eq (p : Sites P) : n (paperSetup P) p = p.1 + 1 :=
  (@Nat.card_eq_fintype_card _ ((paperSetup P).fL p)).symm.trans (RegFacts.card250 p.1)

/-- `V_i ≥ 0`, from `NuFact` (line 640). -/
theorem vNonneg : ∀ i, 0 ≤ (paperSetup P).V i := fun i =>
  (RegFacts.nu250 (bandSet P.c (P.w i)) (fun _ h => (mem_bandSet.mp h).1)).1

lemma filter_map_val (i : Fin P.K) :
    ((Finset.univ.filter (fun p : Sites P => bandOf P p = i)).map
      ⟨Subtype.val, Subtype.val_injective⟩) = bandSet P.c (P.w i) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (bandOf_eq_iff P p i).mp hp
  · intro hx
    have hU : x ∈ U P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
    exact ⟨⟨x, hU⟩, (bandOf_eq_iff P ⟨x, hU⟩ i).mpr hx, rfl⟩

/-- `∑_{p ∈ P_i} ν_i(p) ≤ 1`, from `NuFact` and `CardFact` (line 640). -/
theorem nuSum' (i : Fin P.K) : ∑ p ∈ Finset.univ.filter (fun p : Sites P => bandOf P p = i),
    nu (paperSetup P) p ≤ 1 := by
  have hfact := (RegFacts.nu250 (bandSet P.c (P.w i)) (fun _ h => (mem_bandSet.mp h).1)).2
  have hcongr : ∀ p ∈ Finset.univ.filter (fun p : Sites P => bandOf P p = i),
      nu (paperSetup P) p = (Vband P i * ((p.1 : ℝ) + 1))⁻¹ := by
    intro p hp
    have hb : bandOf P p = i := (Finset.mem_filter.mp hp).2
    unfold nu
    rw [n_eq P p]
    change (Vband P (bandOf P p) * (((p.1 + 1 : ℕ)) : ℝ))⁻¹ = _
    rw [hb, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl hcongr]
  have hmap := Finset.sum_map (Finset.univ.filter (fun p : Sites P => bandOf P p = i))
    ⟨Subtype.val, Subtype.val_injective⟩ (fun x : ℕ => (Vband P i * ((x : ℝ) + 1))⁻¹)
  rw [filter_map_val P i] at hmap
  simp only [Function.Embedding.coeFn_mk] at hmap
  rw [← hmap]
  exact hfact

theorem nuSum : ∀ i, ∑ p ∈ Finset.univ.filter (fun p => (paperSetup P).band p = i),
    nu (paperSetup P) p ≤ 1 :=
  fun i => nuSum' P i

/-- The T3 bound for the paper's data: for every matrix `AAA` with the support of (eq:A), and every
family of bounds `c_{St,I}` of `M_B^{St,I}` with `B = K R`, `|M_R| ≤ (∑ c_{St,I})^{2R}`. -/
theorem paper_moment_bound (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ)
    (hA : PaperSupport P AAA) (R : ℕ) (c : Finset (Fin P.K) → Finset (Fin P.K) → ℝ)
    (hc : ∀ St I, IsBound (MB (paperSetup P) AAA St I (P.K * R)) (c St I)) :
    ‖moment (paperSetup P) AAA R‖ ≤ (∑ St, ∑ I, c St I) ^ (2 * R) :=
  root (paperSetup P) AAA (linesAgree P AAA hA) (fun s t h => (hA s t h).1) (vNonneg P)
    (nuSum P) R c hc

/-- T2 for the paper's data: `M_R = ⟨u, (A A^*)^R u⟩` and `‖u‖² ≤ 1`. -/
theorem paper_vacuum (AAA : Matrix (State (paperSetup P)) (State (paperSetup P)) ℂ)
    (hA : PaperSupport P AAA) (R : ℕ) :
    moment (paperSetup P) AAA R =
        star (bu (paperSetup P)) ⬝ᵥ ((bA (paperSetup P) AAA * (bA (paperSetup P) AAA)ᴴ) ^ R *ᵥ
          bu (paperSetup P)) ∧
      normSq (bu (paperSetup P)) ≤ 1 :=
  ⟨vacuumIdentity (paperSetup P) AAA (linesAgree P AAA hA) R,
    (vacuumNorm (paperSetup P) (vNonneg P) (nuSum P)).2.2.2⟩

end AuditT23
