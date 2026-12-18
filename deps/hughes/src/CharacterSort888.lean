import OrthogonalityKernel888

namespace TypeIPricing888

open Classical Finset DirichletCharacter

noncomputable section

/-- Positive divisor and primitive character, each occurring exactly once. -/
abbrev PrimitivePairs (y : ℕ) :=
  (r : {r : ℕ // r ∈ y.divisors}) × {ψ : DirichletCharacter ℂ r.1 // ψ.IsPrimitive}

def liftPair (y : ℕ) (p : PrimitivePairs y) : DirichletCharacter ℂ y :=
  changeLevel (Nat.dvd_of_mem_divisors p.1.2) p.2.1

theorem liftPair_conductor (y : ℕ) (hy : 1 ≤ y) (p : PrimitivePairs y) :
    (liftPair y p).conductor = p.1.1 := by
  let : NeZero y := ⟨by omega⟩
  rw [liftPair, conductor_changeLevel]
  exact p.2.2

theorem liftPair_bijective (y : ℕ) (hy : 1 ≤ y) : Function.Bijective (liftPair y) := by
  let : NeZero y := ⟨by omega⟩
  constructor
  · rintro ⟨⟨r, hr⟩, ψ⟩ ⟨⟨s, hs⟩, φ⟩ h
    have hc := congrArg DirichletCharacter.conductor h
    rw [liftPair_conductor y hy, liftPair_conductor y hy] at hc
    change r = s at hc
    subst s
    have hp : ψ = φ := by
      apply Subtype.ext
      exact changeLevel_injective (Nat.dvd_of_mem_divisors hr) h
    subst φ
    rfl
  · intro χ
    refine ⟨⟨⟨χ.conductor, ?_⟩, ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩
    · exact χ.changeLevel_primitiveCharacter

def allCharacterEquiv (y : ℕ) (hy : 1 ≤ y) :
    PrimitivePairs y ≃ DirichletCharacter ℂ y :=
  Equiv.ofBijective (liftPair y) (liftPair_bijective y hy)

theorem sum_characters_by_conductor (y : ℕ) (hy : 1 ≤ y)
    (F : DirichletCharacter ℂ y → ℂ) :
    (∑ χ : DirichletCharacter ℂ y, F χ) =
      ∑ r : {r : ℕ // r ∈ y.divisors},
        ∑ ψ : {ψ : DirichletCharacter ℂ r.1 // ψ.IsPrimitive},
          F (changeLevel (Nat.dvd_of_mem_divisors r.2) ψ.1) := by
  simpa only [Fintype.sum_sigma, allCharacterEquiv, Equiv.ofBijective_apply, liftPair] using
    (Equiv.sum_comp (allCharacterEquiv y hy) F).symm

theorem lift_value_full_indicator (r y : ℕ) (hry : r ∣ y)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    changeLevel hry ψ (n : ZMod y) =
      if Nat.Coprime y n then ψ (n : ZMod r) else 0 := by
  by_cases h : Nat.Coprime y n
  · rw [ite_eq_left h]
    simpa only [Int.cast_natCast] using
      changeLevel_eq_cast_of_dvd' ψ hry (Nat.isCoprime_iff_coprime.mpr h.symm)
  · rw [ite_eq_right h]
    exact MulChar.map_nonunit _ (by
      simpa only [ZMod.isUnit_iff_coprime, Nat.coprime_comm] using h)

theorem progression_primitive (y : ℕ) (hy : 1 ≤ y) (ν : ℤ)
    (hν : Nat.Coprime y ν.natAbs) (s : Finset ℕ) (a : ℕ → ℂ) :
    ∑ N ∈ s.filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]), a N =
      (y.totient : ℂ)⁻¹ * ∑ r : {r : ℕ // r ∈ y.divisors},
        ∑ ψ : {ψ : DirichletCharacter ℂ r.1 // ψ.IsPrimitive},
          (starRingEnd ℂ) (ψ.1 (ν : ZMod r.1)) *
            ∑ N ∈ s, if Nat.Coprime y N then a N * ψ.1 (N : ZMod r.1) else 0 := by
  rw [progression_characters y hy ν hν s a, sum_characters_by_conductor y hy]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro ψ _
  have hc : IsCoprime ν (y : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa only [Int.natAbs_natCast] using hν.symm
  rw [changeLevel_eq_cast_of_dvd' ψ.1 (Nat.dvd_of_mem_divisors r.2) hc]
  congr 1
  apply Finset.sum_congr rfl
  intro N _
  rw [lift_value_full_indicator]
  split_ifs <;> simp


end

end TypeIPricing888
