import EnginePos
namespace EnginePosIVCount
open Reg Count Dirty Matrix Engine EnginePos

variable (p : ℕ) [Fact p.Prime]

theorem det_entries (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

def atInfinity (t : {a : ZMod p // a ≠ 0} × ZMod p) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![0, t.1.1; -t.1.1⁻¹, t.2], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ t.1.2]⟩

def infinity_equiv (ν : ℤ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // ellSL p ν g = none} ≃
      ({a : ZMod p // a ≠ 0} × ZMod p) := by
  refine {
    toFun := fun g => (⟨g.1 0 1, ?_⟩, g.1 1 1)
    invFun := fun t => ⟨atInfinity p t, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h0 : g.1 0 0 = 0 := by
      by_contra h
      simpa [ellSL, lineZ, h] using g.2
    have hd := det_entries p g.1
    intro he
    simp [h0, he] at hd
  · simp [atInfinity, ellSL, lineZ]
  · intro g
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have h0 : g.1 0 0 = 0 := by
      by_contra h
      simpa [ellSL, lineZ, h] using g.2
    have hd := det_entries p g.1
    have hb : g.1 0 1 ≠ 0 := by
      intro he
      simp [h0, he] at hd
    have hc : -(g.1 0 1)⁻¹ = g.1 1 0 := by
      apply (mul_left_cancel₀ hb)
      simp only [h0, zero_mul, zero_sub, neg_eq_iff_eq_neg] at hd
      rw [mul_neg, mul_inv_cancel₀ hb]
      exact hd.symm
    fin_cases i <;> fin_cases j <;> simp [atInfinity, h0, hc]
  · intro t
    rfl

def atSlope (ν : ℤ) (hn : (ν : ZMod p) ≠ 0) (x : ZMod p)
    (t : {a : ZMod p // a ≠ 0} × ZMod p) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![t.1.1, (ν : ZMod p)⁻¹ * x * t.1.1;
      t.2, t.1.1⁻¹ * (1 + ((ν : ZMod p)⁻¹ * x * t.1.1) * t.2)], by
    rw [Matrix.det_fin_two]
    change t.1.1 * (t.1.1⁻¹ * (1 + ((ν : ZMod p)⁻¹ * x * t.1.1) * t.2)) -
      ((ν : ZMod p)⁻¹ * x * t.1.1) * t.2 = 1
    rw [← mul_assoc, mul_inv_cancel₀ t.1.2, one_mul]
    ring⟩

def slope_equiv (ν : ℤ) (hn : (ν : ZMod p) ≠ 0) (x : ZMod p) :
    {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // ellSL p ν g = some x} ≃
      ({a : ZMod p // a ≠ 0} × ZMod p) := by
  refine {
    toFun := fun g => (⟨g.1 0 0, ?_⟩, g.1 1 0)
    invFun := fun t => ⟨atSlope p ν hn x t, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro h0
    simpa [ellSL, lineZ, h0] using g.2
  · simp [atSlope, ellSL, lineZ, t.1.2, hn]
    field_simp [t.1.2]
    <;> ring
  · intro g
    have ha : g.1 0 0 ≠ 0 := by
      intro he
      simpa [ellSL, lineZ, he] using g.2
    have hx : (ν : ZMod p) * g.1 0 1 * (g.1 0 0)⁻¹ = x := by
      simpa [ellSL, lineZ, ha] using g.2
    have hb : (ν : ZMod p)⁻¹ * x * g.1 0 0 = g.1 0 1 := by
      apply (mul_left_cancel₀ hn)
      simp only [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      exact ((mul_inv_eq_iff_eq_mul₀ ha).1 hx).symm
    have hd := det_entries p g.1
    have he : (g.1 0 0)⁻¹ * (1 + ((ν : ZMod p)⁻¹ * x * g.1 0 0) * g.1 1 0) = g.1 1 1 := by
      rw [hb]
      apply (mul_left_cancel₀ ha)
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      linear_combination -hd
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hb
    · rfl
    · exact he
  · intro t
    rfl

theorem count (ν : ℤ) (hn : ¬ (p : ℤ) ∣ ν) (lam : Option (ZMod p)) :
    (Finset.univ.filter (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
      ellSL p ν g = lam)).card = p * (p - 1) := by
  have hν : (ν : ZMod p) ≠ 0 := fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd ν p).1 h)
  rw [← Fintype.card_subtype]
  have hcard : Fintype.card ({a : ZMod p // a ≠ 0} × ZMod p) = p * (p - 1) := by
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    exact Nat.mul_comm _ _
  cases lam with
  | none => exact (Fintype.card_congr (infinity_equiv p ν)).trans hcard
  | some x => exact (Fintype.card_congr (slope_equiv p ν hν x)).trans hcard
end EnginePosIVCount
