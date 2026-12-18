import RootNonvac461

/-!
# unit, part 1: generic inputs for the joint non-vacuity n21 (`EngineRoot.JointNonvac461`)

* `prime_block`: iterated Bertrand (copied from the closed EngineDet proof file
 BPrimeSelection, unchanged).
* `onePosition`, `oneCompanion`: a one-point position set and companion (copied from the closed
 BDataConstruction), used only to fill the unused `ρ, Zz, W` fields of the arithmetic data.
* `bandW w`, `dataW J w`: one band `(e^w, e^{2w}]` of primes in the exact form of `Engine.BHyp` at `c = 2`.
* `root_family`: for `0 < A`, `0 < B`, `1 ≤ T` and every `X`, a family `Xf` with `IsRootData` on the
 closed box (the geometric part of target Z; copied from the closed RootZGeometry and re-proved here,
 so that no closed node is assumed).
* `dZ_le_sub_int`: `‖y‖ ≤ |y - n|` for every integer `n`.
-/

namespace JointNonvac530

open Reg Count Dirty Engine EngineRoot

/-- Bertrand iteration with exact cardinality and an explicit common upper bound. -/
theorem prime_block (m N : ℕ) (hN : 0 < N) :
    ∃ s : Finset ℕ, s.card = m ∧
      ∀ p ∈ s, p.Prime ∧ N < p ∧ p ≤ 2 ^ m * N := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, hp⟩ := ih
    have hb : 0 < 2 ^ m * N := Nat.mul_pos (pow_pos (by decide) _) hN
    obtain ⟨q, hq, hqlo, hqhi⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (2 ^ m * N) (Nat.ne_of_gt hb)
    have hn : N ≤ 2 ^ m * N := by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      nlinarith
    have hqs : q ∉ s := by
      intro h
      exact (not_lt_of_ge (hp q h).2.2) hqlo
    refine ⟨insert q s, by simp [hqs, hs], ?_⟩
    intro p hp'
    rcases Finset.mem_insert.1 hp' with rfl | hp'
    · refine ⟨hq, lt_of_le_of_lt hn hqlo, ?_⟩
      calc p ≤ 2 * (2 ^ m * N) := hqhi
           _ = 2 ^ (m + 1) * N := by ring
    · obtain ⟨hprime, hlo, hhi⟩ := hp p hp'
      refine ⟨hprime, hlo, hhi.trans ?_⟩
      calc 2 ^ m * N ≤ 2 * (2 ^ m * N) := by omega
           _ = 2 ^ (m + 1) * N := by ring

/-- One admissible position and its determinant-one companion. -/
def onePosition : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

def oneCompanion : Count.CompanionChoice onePosition where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

/-- The band of `Engine.BHyp` at `c = 2`: primes `p` with `e^w < p ≤ ⌊e^{2w}⌋`. -/
noncomputable def bandW (w : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (2 * w)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))

/-- One band (`K = 1`), `J`, the band `bandW w`, start `w`; the unused model fields are trivial. -/
noncomputable def dataW (J : ℕ) (w : ℝ) : Data :=
  ⟨1, J, fun _ => bandW w, fun _ => w, 0, onePosition, oneCompanion⟩

theorem mem_bandW (w : ℝ) (p : ℕ) (hp : p.Prime) (hlo : Real.exp w < (p : ℝ))
    (hhi : (p : ℝ) ≤ Real.exp (2 * w)) : p ∈ bandW w := by
  unfold bandW
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, hp, hlo⟩
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi)

theorem prime_of_mem_bandW {w : ℝ} {p : ℕ} (hp : p ∈ bandW w) : p.Prime :=
  (Finset.mem_filter.mp hp).2.1

theorem le_of_mem_bandW {w : ℝ} {p : ℕ} (hp : p ∈ bandW w) : (p : ℝ) ≤ Real.exp (2 * w) := by
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have h' : p ≤ ⌊Real.exp (2 * w)⌋₊ := Nat.lt_succ_iff.mp h
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mp h'

/-! ## The root-data family (geometric part of target Z, re-proved) -/

/-- A fixed Bezout completion works for every primitive integer vector. -/
def bezoutCompanion (z : Vec) : Vec := (-Int.gcdB z.1 z.2, Int.gcdA z.1 z.2)

theorem bezout_det (z : Vec) (hz : Primitive z) : det z (bezoutCompanion z) = 1 := by
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  simpa [det, bezoutCompanion, sub_neg_eq_add] using h.symm

open Classical in
theorem scaled_tau_bounds (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A)
    (z : Vec) (hz : z ∈ Zset ν A B T s t0 r) :
    1 ≤ s * tau ((ν : ℝ) * r) z ∧ s * tau ((ν : ℝ) * r) z ≤ 16 := by
  have h := (Finset.mem_filter.mp hz).2
  have hl : A * 1 ≤ A * (s * tau ((ν : ℝ) * r) z) := by
    simpa only [gEr, mul_one, mul_assoc] using h.2.1
  have hu : A * (s * tau ((ν : ℝ) * r) z) ≤ A * 16 := by
    simpa only [gEr, mul_assoc, mul_comm A 16] using h.2.2.1
  exact ⟨(mul_le_mul_iff_right₀ hA).mp hl, (mul_le_mul_iff_right₀ hA).mp hu⟩

open Classical in
theorem primitive_mem (ν : ℤ) (A B T s t0 r : ℝ) (z : Vec)
    (hz : z ∈ Zset ν A B T s t0 r) : Primitive z :=
  (Finset.mem_filter.mp hz).2.1.1

open Classical in
theorem root_mem (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hT : 1 ≤ T) (hs : 1 ≤ s) (hsu : s ≤ 16) (ht : 1 ≤ t0) (htu : t0 ≤ 2) :
    e1 ∈ Zset ν A B T s t0 r := by
  have hf : (1 : ℤ) ≤ ⌊T⌋ := Int.le_floor.mpr (by simpa using hT)
  have hAz : A ≤ A * s := by nlinarith
  have hAu : A * s ≤ 16 * A := by nlinarith
  have hBz : B ≤ B * t0 := by nlinarith
  have hBu : B * t0 ≤ 2 * B := by nlinarith
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨by dsimp [e1]; omega, hf⟩
    · exact Finset.mem_Icc.mpr ⟨by dsimp [e1]; omega, by dsimp [e1]; omega⟩
  · simpa [Cnu, Primitive, e1, gEr, tau] using And.intro hAz (And.intro hAu (And.intro hBz hBu))

theorem ratio_bounds (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0 < A) (hs : 0 < s)
    (z : Vec) (hz : z ∈ Zset ν A B T s t0 r)
    (z' : Vec) (hz' : z' ∈ Zset ν A B T s t0 r) :
    (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
    tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16 := by
  obtain ⟨hl, hu⟩ := scaled_tau_bounds ν A B T s t0 r hA z hz
  obtain ⟨hl', hu'⟩ := scaled_tau_bounds ν A B T s t0 r hA z' hz'
  have hp : 0 < tau ((ν : ℝ) * r) z := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hn)
    linarith
  have hab : tau ((ν : ℝ) * r) z ≤ 16 * tau ((ν : ℝ) * r) z' := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith
  have hba : tau ((ν : ℝ) * r) z' ≤ 16 * tau ((ν : ℝ) * r) z := by
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr hba⟩

theorem exists_root_data (ν : ℤ) (A B T s t0 r : ℝ)
    (he : e1 ∈ Zset ν A B T s t0 r)
    (hp : ∀ z ∈ Zset ν A B T s t0 r, Primitive z)
    (hr : ∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
      tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16)
    (X : Data) : ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr := by
  let P : PositionSet ((ν : ℝ) * r) := ⟨Zset ν A B T s t0 r, hp, he, hr⟩
  let W : CompanionChoice P :=
    ⟨fun z => bezoutCompanion z.val, fun z => bezout_det z.val (hp z.val z.property)⟩
  exact ⟨⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, P, W⟩, P, W, rfl, rfl⟩

/-- A whole family of root data on the box, for positive scales and `T ≥ 1`. -/
theorem root_family (X : Data) (ν : ℤ) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B) (hT : 1 ≤ T) :
    ∃ Xf : ℝ → ℝ → ℝ → Data, ∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
      IsRootData X ν A B T s t0 r (Xf s t0 r) := by
  classical
  refine ⟨fun s t0 r => if h : ∃ Xr, IsRootData X ν A B T s t0 r Xr then h.choose else X, ?_⟩
  intro s t0 r hs hsu ht htu _ _
  have he := root_mem ν A B T s t0 r hA hB hT hs hsu ht htu
  have hex := exists_root_data ν A B T s t0 r he (primitive_mem ν A B T s t0 r)
    (ratio_bounds ν A B T s t0 r hA (by linarith)) X
  dsimp only
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

/-- `‖y‖ ≤ |y - n|` for every integer `n`. -/
theorem dZ_le_sub_int (y : ℝ) (n : ℤ) : dZ y ≤ |y - n| := round_le y n

end JointNonvac530
