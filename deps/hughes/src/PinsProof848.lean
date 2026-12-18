import EngAsmPins

/-! Local proofs of the pins of EngAsmPins. Not submitted to the gate before the audit. -/

namespace PinsProof848

open Dirty EngineEnd EngineAsm EngineAsmPins

theorem alphaZero : AlphaZero := by
  intro X ν M N γ ξ β
  simp [EngSum]

theorem noPrime : NoPrime := by
  rintro X ν M N γ ξ α β ⟨i, hi⟩
  have : IsEmpty (Tup X) := ⟨fun a => by
    have h := (a i).2
    simp only [Dirty.P, Finset.mem_filter] at h
    exact hi _ h.1 h.2⟩
  simp [EngSum]

theorem noJ : NoJ := by
  intro X J' ν M N γ ξ α β
  rfl

theorem bandsOnly : BandsOnly := by
  intro X X' hK hb ν M N γ ξ α β
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  obtain ⟨K', J', band', w', ρ', Zz', W'⟩ := X'
  simp only at hK
  subst hK
  have : band = band' := funext fun i => hb i
  subst this
  rfl

theorem sigProd : SigProd := by
  intro X hdisj ξ a
  have hmem : ∀ i, (a i).1 ∈ X.band i ∧ ((a i).1).Prime := fun i => Finset.mem_filter.1 (a i).2
  have hinj : Function.Injective (fun i => (a i).1) := by
    intro i j hij
    by_contra hne
    have hi := (hmem i).1
    have hj := (hmem j).1
    simp only at hij
    rw [hij] at hi
    exact Finset.disjoint_left.1 (hdisj i j hne) hi hj
  have h1 : (∏ i, (a i).1) = ∏ p ∈ Finset.univ.image (fun i => (a i).1), p := by
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]
  have h2 : (∏ p ∈ Finset.univ.image (fun i => (a i).1), p).primeFactors =
      Finset.univ.image (fun i => (a i).1) :=
    Nat.primeFactors_prod (fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact (hmem i).2)
  show ∏ p ∈ (∏ i, (a i).1).primeFactors, ξ p = ∏ i, ξ (a i).1
  rw [h1, h2, Finset.prod_image (fun i _ j _ h => hinj h)]

theorem bandForm : BandForm := by
  have h5 : Real.exp (Real.log 5 / Real.log 2 * Real.log 2) = 5 := by
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    exact Real.exp_log (by norm_num)
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  unfold BandForm
  rw [h5, h2]
  have hf : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  rw [hf]
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp6, hpr, hp2⟩
    have : 2 < p := by exact_mod_cast hp2
    interval_cases p <;> first | omega | (exfalso; norm_num at hpr)
  · rintro (rfl | rfl) <;> norm_num

theorem sum_pi_two {α : Fin 2 → Type} [∀ i, Fintype (α i)] (g : α 0 → α 1 → ℂ) :
    ∑ a : (i : Fin 2) → α i, g (a 0) (a 1) = ∑ x : α 0, ∑ y : α 1, g x y := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv α) _ _ (fun a => rfl)

/-- The sum over the tuples of a two-band family, as a double sum over the two prime sets. -/
theorem sum_tup_two (X : Data) (hK : X.K = 2) (f : ℕ → ℕ → ℂ) :
    ∑ a : Tup X, f (a ⟨0, by omega⟩).1 (a ⟨1, by omega⟩).1 =
      ∑ p ∈ P X ⟨0, by omega⟩, ∑ q ∈ P X ⟨1, by omega⟩, f p q := by
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  simp only at hK
  subst hK
  have := sum_pi_two (α := fun i : Fin 2 => {p : ℕ // p ∈ P ⟨2, J, band, w, ρ, Zz, W⟩ i})
    (fun x y => f x.1 y.1)
  refine this.trans ?_
  rw [← Finset.sum_coe_sort (P ⟨2, J, band, w, ρ, Zz, W⟩ ⟨0, Nat.zero_lt_two⟩)]
  refine Fintype.sum_congr _ _ (fun x => ?_)
  rw [← Finset.sum_coe_sort (P ⟨2, J, band, w, ρ, Zz, W⟩ ⟨1, Nat.one_lt_two⟩)]
  rfl

theorem value : Value := by
  intro X hK hb
  have hP0 : P X ⟨0, by omega⟩ = {2} := by
    unfold Dirty.P; rw [hb, if_pos rfl]; decide
  have hP1 : P X ⟨1, by omega⟩ = {3, 5} := by
    unfold Dirty.P; rw [hb, if_neg (by simp)]; decide
  have hfl1 : ⌊(2 : ℝ) * (7 / 4)⌋ = 3 := by norm_num [Int.floor_eq_iff]
  have hfl2 : ⌊(2 : ℝ) * 3⌋ = 6 := by norm_num [Int.floor_eq_iff]
  have hI3 : Finset.Icc (1 : ℤ) 3 = {1, 2, 3} := by decide
  have hI6 : Finset.Icc (1 : ℤ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hav : ∀ a : Tup X, aval a = (a ⟨0, by omega⟩).1 * (a ⟨1, by omega⟩).1 := by
    intro a
    obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
    simp only at hK
    subst hK
    simp [aval, Fin.prod_univ_two]
  have hsig6 : sig (fun p => (p : ℂ) + Complex.I) 6 = (2 + Complex.I) * (3 + Complex.I) := by
    have : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
      rfl
    simp [sig, this]
  have hsig10 : sig (fun p => (p : ℂ) + Complex.I) 10 = (2 + Complex.I) * (5 + Complex.I) := by
    have : (10 : ℕ).primeFactors = {2, 5} := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_five]
      rfl
    simp [sig, this]
  unfold EngSum
  simp_rw [hav]
  rw [sum_tup_two X hK (fun p q => sig (fun p => (p : ℂ) + Complex.I) (p * q) *
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊(2 : ℝ) * (7 / 4)⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊(2 : ℝ) * 3⌋,
        if ((p * q : ℕ) : ℤ) ∣ m * kk + -12 then
          (((((m * kk + -12) / ((p * q : ℕ) : ℤ)) : ℤ) : ℂ) + 2 * Complex.I) * ((m : ℂ) + Complex.I) *
            ((kk : ℂ) - Complex.I) else 0)]
  rw [hP0, hP1, hfl1, hfl2, hI3, hI6]
  simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
  norm_num [hsig6, hsig10]
  apply Complex.ext <;> simp <;> norm_num

/-- Non-vacuity of `Value`: a `Data` with these two bands exists (one-point position set at `ρ = 0`). -/
def pos0 : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    show Int.gcd 1 0 = 1
    rfl
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst hz hz'
    norm_num [Count.tau, Count.e1]

def comp0 : Count.CompanionChoice pos0 where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    simp only [pos0, Finset.mem_singleton] at hz
    subst hz
    show (1 : ℤ) * 1 - 0 * 0 = 1
    norm_num

theorem value_nonvacuous : ∃ X : Data, X.K = 2 ∧
    ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 4} else {1, 3, 5} :=
  ⟨⟨2, 0, fun i => if (i : ℕ) = 0 then {2, 4} else {1, 3, 5}, fun _ => 0, 0, pos0, comp0⟩, rfl, fun _ => rfl⟩

theorem pins : Pins := ⟨alphaZero, noPrime, noJ, bandsOnly, value, sigProd, bandForm⟩

end PinsProof848
