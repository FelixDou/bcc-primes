import Estimate732
namespace PrimProbe732
open Finset
noncomputable def sumChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n

lemma coarse (B K : ℝ) (hB : 0 < B) (hK : 0 ≤ K)
    (hinput : ∀ (d : ℕ) (ψ : DirichletCharacter ℂ d), 1 ≤ d → ψ.IsPrimitive →
      ∀ y : ℝ, 2 ≤ y → ‖sumChi ψ y‖ ≤ K * Real.sqrt d * y * Real.log y ^ (-B))
    (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 4 ≤ x) :
    ‖sumChi χ x‖ ≤
      (K * (q:ℝ) * x * (Real.log x / 2) ^ (-B) +
        x * (Real.sqrt (Real.sqrt x))⁻¹) * (q:ℝ)^2 := by
  classical
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hsq : Real.sqrt χ.conductor ≤ (q:ℝ) := by
    have hdqr : (χ.conductor:ℝ) ≤ (q:ℝ) := by exact_mod_cast hdq
    apply (Real.sqrt_le_sqrt hdqr).trans
    exact (Real.sqrt_le_left (show (0:ℝ) ≤ q by positivity)).mpr (by nlinarith)
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx2 : (2:ℝ) ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    norm_num at this ⊢
    exact this
  have hsxsq := Real.sq_sqrt hx0.le
  let s := (Icc 1 ⌊x⌋₊).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ∣ q)
  let C := K * (q:ℝ) * x * (Real.log x / 2)^(-B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsup : ∀ a ∈ s, a ≠ 0 ∧ ∀ p ∈ a.primeFactors, p ∣ q := by
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact ⟨Nat.ne_of_gt (mem_Icc.mp ha).1,hp⟩
  have heq : sumChi χ x = ∑ a ∈ s, χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a) := by
    rw [sumChi, summatory]
    simp only [s, sum_filter, sumChi]
    apply sum_congr rfl
    intro a ha
    split_ifs <;> simp
  have hsmall : ∀ a ∈ s, (a:ℝ) ≤ Real.sqrt x →
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤ C * (a:ℝ)⁻¹ := by
    intro a ha has
    have ha0 : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (hsup a ha).1
    have hy : Real.sqrt x ≤ x / (a:ℝ) := by
      apply (le_div_iff₀ ha0).mpr
      nlinarith [mul_le_mul_of_nonneg_left has hsx.le]
    have hy2 : 2 ≤ x/(a:ℝ) := hsx2.trans hy
    have hly : Real.log x / 2 ≤ Real.log (x/(a:ℝ)) := by
      rw [← Real.log_sqrt hx0.le]
      exact Real.log_le_log hsx hy
    have hpow : Real.log (x/(a:ℝ))^(-B) ≤ (Real.log x/2)^(-B) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hly (by linarith)
    have hh := hinput χ.conductor χ.primitiveCharacter hd χ.primitiveCharacter_isPrimitive (x/a) hy2
    calc
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
          ‖sumChi χ.primitiveCharacter (x/a)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      _ ≤ K * Real.sqrt χ.conductor * (x/(a:ℝ)) * Real.log (x/(a:ℝ))^(-B) := hh
      _ ≤ K * (q:ℝ) * (x/(a:ℝ)) * (Real.log x/2)^(-B) := by
        gcongr
        exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      _ = C * (a:ℝ)⁻¹ := by dsimp [C]; ring
  have hlarge : ∀ a ∈ s,
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤ x * (a:ℝ)⁻¹ := by
    intro a ha
    have ha0 : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (hsup a ha).1
    calc
      ‖χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
          ‖sumChi χ.primitiveCharacter (x/a)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
      _ ≤ x/(a:ℝ) := sum_trivial _ hd _ _ (by positivity)
      _ = x * (a:ℝ)⁻¹ := div_eq_mul_inv ..
  have hm1 : ∑ a ∈ s.filter (fun a : ℕ => (a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹ ≤ (q:ℝ)^2 :=
    reciprocal_mass q hq _ (fun a ha => hsup a (mem_filter.mp ha).1)
  have hm2 : ∑ a ∈ s.filter (fun a : ℕ => ¬(a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹ ≤
      (Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2 :=
    reciprocal_tail q hq _ x hx0 (fun a ha => hsup a (mem_filter.mp ha).1)
      (fun a ha => lt_of_not_ge (mem_filter.mp ha).2)
  rw [heq]
  calc
    ‖∑ a ∈ s, χ.primitiveCharacter a * sumChi χ.primitiveCharacter (x/a)‖ ≤
        ∑ a ∈ s, if (a:ℝ) ≤ Real.sqrt x then C*(a:ℝ)⁻¹ else x*(a:ℝ)⁻¹ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro a ha
      split_ifs with h
      · exact hsmall a ha h
      · exact hlarge a ha
    _ = C * (∑ a ∈ s.filter (fun a : ℕ => (a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹) +
        x * (∑ a ∈ s.filter (fun a : ℕ => ¬(a:ℝ) ≤ Real.sqrt x), (a:ℝ)⁻¹) := by
      rw [sum_ite, mul_sum, mul_sum]
    _ ≤ C * (q:ℝ)^2 + x * ((Real.sqrt (Real.sqrt x))⁻¹ * (q:ℝ)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hm1 hC) (mul_le_mul_of_nonneg_left hm2 hx0.le)
    _ = _ := by dsimp [C]; ring

end PrimProbe732
