import TypeIPlan

namespace TypeIPricing888

open DirichletCharacter

noncomputable section

/-- A value formula for an arbitrary lift, without a coprimality assumption on r,d. -/
theorem lift_value (r d : ℕ) (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    changeLevel (Nat.dvd_mul_right r d) ψ (n : ZMod (r * d)) =
      ψ (n : ZMod r) * if Nat.Coprime n d then 1 else 0 := by
  by_cases hnd : Nat.Coprime n d
  · rw [ite_eq_left hnd, mul_one]
    by_cases hnr : Nat.Coprime n r
    · have hny : Nat.Coprime n (r * d) := hnr.mul_right hnd
      simpa only [Int.cast_natCast] using
        changeLevel_eq_cast_of_dvd' ψ (Nat.dvd_mul_right r d)
          (Nat.isCoprime_iff_coprime.mpr hny)
    · have hny : ¬ Nat.Coprime n (r * d) := by
        simp only [Nat.coprime_mul_iff_right, hnr, false_and, not_false_eq_true]
      rw [MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hny),
        MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hnr)]
  · have hny : ¬ Nat.Coprime n (r * d) := by
      simp only [Nat.coprime_mul_iff_right, hnd, and_false, not_false_eq_true]
    rw [ite_eq_right hnd, mul_zero,
      MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hny)]

theorem lift_value_quotient (r y : ℕ) (hr : r ≠ 0) (hry : r ∣ y)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    changeLevel hry ψ (n : ZMod y) =
      ψ (n : ZMod r) * if Nat.Coprime n (y / r) then 1 else 0 := by
  rcases hry with ⟨d, rfl⟩
  simpa only [Nat.mul_div_cancel_left d (Nat.pos_of_ne_zero hr)] using lift_value r d ψ n

theorem primitive_value (y : ℕ) [NeZero y] (χ : DirichletCharacter ℂ y) (n : ℕ) :
    χ (n : ZMod y) = χ.primitiveCharacter (n : ZMod χ.conductor) *
      if Nat.Coprime n (y / χ.conductor) then 1 else 0 := by
  have h := lift_value_quotient χ.conductor y χ.conductor_ne_zero
    χ.conductor_dvd_level χ.primitiveCharacter n
  simpa only [changeLevel_primitiveCharacter] using h

theorem conductor_facts (y : ℕ) (hy : 1 ≤ y) (χ : DirichletCharacter ℂ y) :
    1 ≤ χ.conductor ∧ χ.conductor ∣ y ∧ χ.primitiveCharacter.IsPrimitive ∧
      (∀ n : ℕ, χ (n : ZMod y) =
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          if Nat.Coprime n (y / χ.conductor) then 1 else 0) ∧
      χ.conductor.totient * (y / χ.conductor).totient ≤ y.totient := by
  let : NeZero y := ⟨by omega⟩
  refine ⟨Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero,
    χ.conductor_dvd_level, χ.primitiveCharacter_isPrimitive, primitive_value y χ, ?_⟩
  simpa only [Nat.mul_div_cancel' χ.conductor_dvd_level] using
    Nat.totient_super_multiplicative χ.conductor (y / χ.conductor)

def liftPrimitive (r d : ℕ) (hrd : r * d ≠ 0)
    (ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive}) :
    {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} := by
  let : NeZero (r * d) := ⟨hrd⟩
  exact ⟨changeLevel (Nat.dvd_mul_right r d) ψ.1, by
    rw [conductor_changeLevel]; exact ψ.2⟩

theorem liftPrimitive_bijective (r d : ℕ) (hrd : r * d ≠ 0) :
    Function.Bijective (liftPrimitive r d hrd) := by
  let : NeZero (r * d) := ⟨hrd⟩
  constructor
  · intro ψ₁ ψ₂ h
    apply Subtype.ext
    exact changeLevel_injective (Nat.dvd_mul_right r d) (congrArg Subtype.val h)
  · intro χ
    have hf : χ.1.FactorsThrough r := by
      simpa only [χ.2] using χ.1.factorsThrough_conductor
    have hp : hf.χ₀.IsPrimitive := by
      have hc := conductor_changeLevel hf.χ₀ hf.dvd
      rw [← hf.eq_changeLevel, χ.2] at hc
      exact hc.symm
    refine ⟨⟨hf.χ₀, hp⟩, ?_⟩
    apply Subtype.ext
    exact hf.eq_changeLevel.symm

def conductorFiberEquiv (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} ≃
      {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive} :=
  (Equiv.ofBijective (liftPrimitive r d (by positivity))
    (liftPrimitive_bijective r d (by positivity))).symm

theorem fiber_value (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (χ : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r}) (n : ℕ) :
    χ.1 (n : ZMod (r * d)) =
      (conductorFiberEquiv r d hr hd χ).1 (n : ZMod r) *
        if Nat.Coprime n d then 1 else 0 := by
  have heq := (conductorFiberEquiv r d hr hd).symm_apply_apply χ
  have hv := congrArg (fun z : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r} =>
    z.1 (n : ZMod (r * d))) heq
  change changeLevel (Nat.dvd_mul_right r d)
    (conductorFiberEquiv r d hr hd χ).1 (n : ZMod (r * d)) = _ at hv
  rw [lift_value] at hv
  exact hv.symm

theorem induced_local : TypeIPlan.Induced := by
  constructor
  · exact conductor_facts
  · intro r d hr hd
    exact ⟨conductorFiberEquiv r d hr hd, fiber_value r d hr hd⟩


end

end TypeIPricing888
