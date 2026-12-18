import MajFoldDefs
namespace ArcPointGate839.Char
open scoped BigOperators
noncomputable section
variable (q : ℕ) [NeZero q]
abbrev U := (ZMod q)ˣ
abbrev V := Fin 6 → U q
abbrev D := Fin 6 → DirichletCharacter ℂ q

def tensor (χ : D q) (u : V q) : ℂ := ∏ i, χ i (u i : ZMod q)
def coeff (f : V q → ℂ) (χ : D q) : ℂ :=
  (Fintype.card (V q) : ℂ)⁻¹ * ∑ u : V q, f u * tensor q χ (fun i => (u i)⁻¹)

lemma one_orthog (u v : U q) :
    (∑ χ : DirichletCharacter ℂ q, χ (u⁻¹ : U q) * χ (v : ZMod q)) =
      if u = v then (Fintype.card (U q) : ℂ) else 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)
  simpa only [ZMod.inv_coe_unit, Units.val_inj, ZMod.card_units_eq_totient] using h

lemma tensor_orthog (u v : V q) :
    (∑ χ : D q, tensor q χ (fun i => (u i)⁻¹) * tensor q χ v) =
      if u = v then (Fintype.card (V q) : ℂ) else 0 := by
  classical
  simp only [tensor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 6) (χ : DirichletCharacter ℂ q) =>
    χ (((u i)⁻¹ : U q) : ZMod q) * χ (v i : ZMod q))]
  simp only [one_orthog]
  by_cases h : u = v
  · subst v
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact ite_eq_right hi

theorem expand (f : V q → ℂ) (v : V q) :
    f v = ∑ χ : D q, coeff q f χ * tensor q χ v := by
  classical
  have hcard : (Fintype.card (V q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  calc
    _ = (Fintype.card (V q) : ℂ)⁻¹ *
        ∑ u : V q, f u * (∑ χ : D q, tensor q χ (fun i => (u i)⁻¹) * tensor q χ v) := by
      simp only [coeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = f v := by
      simp only [tensor_orthog, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      field_simp

omit [NeZero q] in
lemma tensor_norm (χ : D q) (u : V q) : ‖tensor q χ u‖ = 1 := by
  simp [tensor, norm_prod, DirichletCharacter.unit_norm_eq_one]

theorem coeff_bound (f : V q → ℂ) (χ : D q) (B : ℝ) (hf : ∀ u, ‖f u‖ ≤ B) :
    ‖coeff q f χ‖ ≤ B := by
  have hc : (0 : ℝ) < Fintype.card (V q) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ‖∑ u : V q, f u * tensor q χ (fun i => (u i)⁻¹)‖ ≤
      (Fintype.card (V q) : ℝ) * B := by
    calc
      _ ≤ ∑ u : V q, ‖f u * tensor q χ (fun i => (u i)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ _u : V q, B := Finset.sum_le_sum (fun u _ => by simpa [norm_mul, tensor_norm] using hf u)
      _ = _ := by simp
  rw [coeff, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
  exact (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hsum)

theorem coeff_sup (f : V q → ℂ) (χ : D q) : ‖coeff q f χ‖ ≤ ‖f‖ :=
  coeff_bound q f χ ‖f‖ (fun u => norm_le_pi_norm f u)

theorem count (_hq : 1 ≤ q) : Fintype.card (D q) ≤ q ^ 6 := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  simp only [D, Fintype.card_fun, Fintype.card_fin, hc]
  exact Nat.pow_le_pow_left (Nat.totient_le q) 6


theorem charExpand (f : V q → ℂ) :
    ∃ c : D q → ℂ, (∀ χ, ‖c χ‖ ≤ ‖f‖) ∧
      (∀ u, f u = ∑ χ : D q, c χ * ∏ i, χ i (u i : ZMod q)) ∧
      Fintype.card (D q) ≤ q ^ 6 := by
  refine ⟨coeff q f, coeff_sup q f, expand q f, count q ?_⟩
  exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)

def integerPhase (h' ν : ℤ) (s0 s0' : ℕ) (z : Fin 6 → ℤ) : ℤ :=
  h' * (z 1 * s0 * z 2 * z 3 - z 0 * s0' * z 4 * z 5 - ν * (z 0 - z 1))

def phasePoly (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) : ZMod q :=
  (h' : ZMod q) * ((u 1 : ZMod q) * s0 * (u 2 : ZMod q) * (u 3 : ZMod q) -
    (u 0 : ZMod q) * s0' * (u 4 : ZMod q) * (u 5 : ZMod q) -
    (ν : ZMod q) * ((u 0 : ZMod q) - (u 1 : ZMod q)))

def phase (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) : ℂ :=
  ZMod.stdAddChar (phasePoly q h' ν s0 s0' u)

theorem phase_norm (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) :
    ‖phase q h' ν s0 s0' u‖ = 1 := by
  exact AddChar.norm_apply _ _

theorem phase_lift (h' ν : ℤ) (s0 s0' : ℕ) (u : V q) (z : Fin 6 → ℤ)
    (hz : ∀ i, (z i : ZMod q) = (u i : ZMod q)) :
    phase q h' ν s0 s0' u =
      Complex.exp (2 * Real.pi * Complex.I * (integerPhase h' ν s0 s0' z : ℂ) / (q : ℂ)) := by
  have hpoly : phasePoly q h' ν s0 s0' u = (integerPhase h' ν s0 s0' z : ZMod q) := by
    simp only [phasePoly, integerPhase, Int.cast_mul, Int.cast_sub, Int.cast_natCast, hz]
  rw [phase, hpoly, ZMod.stdAddChar_coe]


end
end ArcPointGate839.Char
