import MsPlan

namespace MellinWork721
open Finset Complex

theorem sum_antidiagonal_interval (f : ℕ → ℕ → ℂ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    (∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ∑ ak ∈ d.divisorsAntidiagonal, f ak.1 ak.2) =
      ∑ u ∈ Icc 1 ⌊b⌋₊, ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊, f u k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun v _ => (⟨v.2.1, v.2.2⟩ : Σ _ : ℕ, ℕ))
  · intro v hv
    obtain ⟨hd, hak⟩ := mem_sigma.mp hv
    obtain ⟨hprod, hd0⟩ := Nat.mem_divisorsAntidiagonal.mp hak
    have hu0 : 0 < v.2.1 := Nat.pos_of_ne_zero (by
      intro h0
      apply hd0
      simpa [h0] using hprod.symm)
    have hk0 : 0 < v.2.2 := Nat.pos_of_ne_zero (by
      intro h0
      apply hd0
      simpa [h0] using hprod.symm)
    have hud : v.2.1 ≤ v.1 := by nlinarith
    have hlow : a ≤ (v.1 : ℝ) := (Nat.ceil_le.mp (mem_Icc.mp hd).1)
    have hhigh : (v.1 : ℝ) ≤ b := (Nat.floor_le hb).trans' (Nat.cast_le.mpr (mem_Icc.mp hd).2)
    have hup : (0 : ℝ) < v.2.1 := Nat.cast_pos.mpr hu0
    have hprodR : (v.2.1 : ℝ) * v.2.2 = (v.1 : ℝ) := by exact_mod_cast hprod
    apply mem_sigma.mpr
    constructor
    · exact mem_Icc.mpr ⟨hu0, hud.trans (mem_Icc.mp hd).2⟩
    · apply mem_Icc.mpr
      constructor
      · apply Nat.ceil_le.mpr
        exact (div_le_iff₀ hup).mpr (by nlinarith)
      · apply Nat.le_floor
        exact (le_div_iff₀ hup).mpr (by nlinarith)
  · intro v hv w hw heq
    obtain ⟨_, hvp⟩ := mem_sigma.mp hv
    obtain ⟨_, hwp⟩ := mem_sigma.mp hw
    have hvprod := (Nat.mem_divisorsAntidiagonal.mp hvp).1
    have hwprod := (Nat.mem_divisorsAntidiagonal.mp hwp).1
    have hu : v.2.1 = w.2.1 := congrArg Sigma.fst heq
    have hk : v.2.2 = w.2.2 := by simpa using congrArg Sigma.snd heq
    have hd : v.1 = w.1 := hvprod.symm.trans (by simpa only [hu, hk] using hwprod)
    exact Sigma.ext hd (heq_of_eq (Prod.ext hu hk))
  · intro v hv
    obtain ⟨hu, hk⟩ := mem_sigma.mp hv
    have hu0 : 0 < v.1 := (mem_Icc.mp hu).1
    have huR : (0 : ℝ) < v.1 := Nat.cast_pos.mpr hu0
    have hlow : a ≤ (v.1 : ℝ) * v.2 := by
      have := Nat.ceil_le.mp (mem_Icc.mp hk).1
      simpa only [mul_comm] using (div_le_iff₀ huR).mp this
    have hhigh : (v.1 : ℝ) * v.2 ≤ b := by
      have hfloor := Nat.floor_le (div_nonneg hb huR.le)
      have hk' : (v.2 : ℝ) ≤ b / (v.1 : ℝ) := (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hfloor
      simpa only [mul_comm] using (le_div_iff₀ huR).mp hk'
    have hk0 : 0 < v.2 := by
      have hprodpos : (0 : ℝ) < (v.1 : ℝ) * v.2 := ha.trans_le hlow
      by_contra hknot
      have hz : v.2 = 0 := Nat.eq_zero_of_not_pos hknot
      simpa only [hz, Nat.cast_zero, mul_zero, lt_self_iff_false] using hprodpos
    refine ⟨⟨v.1 * v.2, (v.1, v.2)⟩, ?_, rfl⟩
    apply mem_sigma.mpr
    constructor
    · apply mem_Icc.mpr
      constructor
      · exact Nat.ceil_le.mpr (by exact_mod_cast hlow)
      · exact Nat.le_floor (by exact_mod_cast hhigh)
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hu0.ne' hk0.ne'⟩
  · intro v hv
    rfl

theorem factor_interval (hfactor : ArcsMSPlan.Factor) (Z a b t : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I)) =
      ∑ u ∈ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z),
        (χ u * (u : ℂ) ^ ((t : ℂ) * I)) *
          ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I) := by
  classical
  let f : ℕ → ℕ → ℂ := fun u k =>
    (if ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
        (χ u * (u : ℂ) ^ ((t : ℂ) * I)) * (χ k * (k : ℂ) ^ ((t : ℂ) * I))
  have hterm : ∀ d, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ) ^ ((t : ℂ) * I) =
      ∑ ak ∈ d.divisorsAntidiagonal, f ak.1 ak.2 := by
    intro d
    have h := congrArg Complex.ofReal (hfactor Z d)
    push_cast at h
    rw [h, sum_mul, sum_mul]
    apply sum_congr rfl
    intro ak hak
    have hd := (Nat.mem_divisorsAntidiagonal.mp hak).1
    rw [← hd, Nat.cast_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    dsimp [f]
    split_ifs <;> norm_num <;> ring
  simp_rw [hterm]
  rw [sum_antidiagonal_interval f a b ha hb, sum_filter]
  apply sum_congr rfl
  intro u hu
  by_cases hsm : ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z
  · dsimp only [f]
    rw [if_pos hsm]
    simp only [if_pos hsm, one_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    ring
  · dsimp only [f]
    rw [if_neg hsm]
    simp only [if_neg hsm, zero_mul, sum_const_zero]

end MellinWork721
