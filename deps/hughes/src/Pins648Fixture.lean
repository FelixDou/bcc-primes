import HeadPins602

/-! Fixture construction adapted from the reviewed n92 implementation aid. -/
namespace Pins648

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

noncomputable def positions : Count.PositionSet (0 : ℝ) where
  points := {Count.e1}
  primitive := by
    intro z hz
    have he : z = Count.e1 := Finset.mem_singleton.mp hz
    subst z
    norm_num [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    have he : z = Count.e1 := Finset.mem_singleton.mp hz
    have he' : z' = Count.e1 := Finset.mem_singleton.mp hz'
    subst z
    subst z'
    norm_num [Count.tau, Count.e1]

noncomputable def companions : Count.CompanionChoice positions where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have he : z.val = Count.e1 := Finset.mem_singleton.mp z.property
    rw [he]
    norm_num [Count.det, Count.e1]

noncomputable abbrev fixture : Dirty.Data where
  K := 1
  J := 0
  band := fun _ => {2, 3}
  w := fun _ => 0
  ρ := 0
  Zz := positions
  W := companions

lemma fixture_spec : EngineHeadPins602.Fixture fixture := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro z; rfl

lemma raw_true : rawQ (-1) 3 2 1 4 1 3 := by
  refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num

lemma raw_false_zero : ¬ rawQ (-1) 2 3 1 1 1 1 := by
  rintro ⟨h, hh, hm, hr⟩
  norm_num at hm
  omega

lemma raw_false_odd : ¬ rawQ (-1) 2 2 1 2 1 2 := by
  rintro ⟨h, hh, hm, hr⟩
  norm_num at hm
  omega

end Pins648

namespace Pins648
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
open EngineHeadPins602

lemma prime_band (i : Fin fixture.K) : P fixture i = {2, 3} := by
  change Finset.filter Nat.Prime {2, 3} = {2, 3}
  decide

lemma vb (i : Fin fixture.K) : Vb fixture i = 5 / 6 := by
  rw [Vb, prime_band]
  norm_num

noncomputable def a2 : Tup fixture := fun i => ⟨2, by rw [prime_band]; simp⟩
noncomputable def a3 : Tup fixture := fun i => ⟨3, by rw [prime_band]; simp⟩

lemma a2_ne_a3 : a2 ≠ a3 := by
  intro h
  have he := congrArg (fun a : Tup fixture => (a 0).val) h
  norm_num [a2, a3] at he

lemma tuple_cases (a : Tup fixture) : a = a2 ∨ a = a3 := by
  have h := (a 0).property
  have h' : (a 0).val ∈ ({2, 3} : Finset ℕ) := by simpa only [prime_band] using h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h'
  rcases h' with h | h
  · left
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Subtype.ext
    exact h
  · right
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Subtype.ext
    exact h

lemma tuple_univ : (Finset.univ : Finset (Tup fixture)) = {a2, a3} := by
  classical
  ext a
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact tuple_cases a

lemma sum_tuples (f : Tup fixture → ℂ) : ∑ a, f a = f a2 + f a3 := by
  classical
  rw [tuple_univ]
  simp [a2_ne_a3]

@[simp] lemma aval_a2 : aval a2 = 2 := by
  change (∏ _i : Fin 1, (2 : ℕ)) = 2
  simp

@[simp] lemma aval_a3 : aval a3 = 3 := by
  change (∏ _i : Fin 1, (3 : ℕ)) = 3
  simp

lemma norm_factor : ((∏ i : Fin fixture.K, Vb fixture i ^ 2 : ℝ) : ℂ)⁻¹ = 36 / 25 := by
  simp_rw [vb]
  norm_num [fixture]

@[simp] lemma sig_two : sig xi 2 = 1 / 2 := by
  have h : Nat.primeFactors 2 = {2} := by norm_num [Nat.primeFactors, Nat.primeFactorsList_prime (by decide : Nat.Prime 2)]
  simp [sig, h, xi]

@[simp] lemma sig_three : sig xi 3 = (1 + Complex.I) / 3 := by
  have h : Nat.primeFactors 3 = {3} := by norm_num [Nat.primeFactors, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
  simp [sig, h, xi]

lemma box2 : Finset.Icc (1 : ℤ) 2 = {1, 2} := by decide
lemma box4 : Finset.Icc (1 : ℤ) 4 = {1, 2, 3, 4} := by decide

end Pins648
