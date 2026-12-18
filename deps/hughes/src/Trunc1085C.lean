import Trunc1085B

/-!
# unit, part C: Rankin's bound for squarefree `Z`-smooth `e > E`, and the divisor count.
-/

namespace Trunc1085

open Finset

/-- `e` squarefree, every prime factor `≤ Z`, `e > E`. -/
def InS (Z E : ℝ) (e : ℕ) : Prop := Squarefree e ∧ (∀ p ∈ e.primeFactors, (p : ℝ) ≤ Z) ∧ E < e

open Classical in
/-- Rankin: `∑_{e ≤ N, e ∈ S} 1/e ≤ E^{-1/log Z} ∏_{p ≤ Z} (1 + e/p)`. -/
theorem rankin {Z E : ℝ} (hZ : 2 ≤ Z) (hE : 0 < E) (N : ℕ) :
    ∑ e ∈ (Ioc 0 N).filter (InS Z E), (1 : ℝ) / e ≤
      E ^ (-(1 / Real.log Z)) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p) := by
  classical
  have hlZ : 0 < Real.log Z := Real.log_pos (by linarith)
  set σ := 1 / Real.log Z with hσdef
  have hσ : 0 < σ := by positivity
  set A := (Ioc 0 N).filter (InS Z E)
  have h1 : ∀ e ∈ A, (1 : ℝ) / e ≤ E ^ (-σ) * (e : ℝ) ^ (σ - 1) := by
    intro e he
    obtain ⟨_, _, hEe⟩ := (mem_filter.1 he).2
    have he0 : (0 : ℝ) < e := lt_trans hE hEe
    have hEσ : E ^ σ ≤ (e : ℝ) ^ σ := Real.rpow_le_rpow hE.le hEe.le hσ.le
    have hEσpos : 0 < E ^ σ := Real.rpow_pos_of_pos hE σ
    rw [Real.rpow_sub_one he0.ne', Real.rpow_neg hE.le]
    calc (1 : ℝ) / e = (E ^ σ)⁻¹ * (E ^ σ / e) := by field_simp
      _ ≤ (E ^ σ)⁻¹ * ((e : ℝ) ^ σ / e) := by gcongr
  have h2 : ∀ e ∈ A, (e : ℝ) ^ (σ - 1) = ∏ p ∈ e.primeFactors, (p : ℝ) ^ (σ - 1) := by
    intro e he
    obtain ⟨hsq, _, _⟩ := (mem_filter.1 he).2
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  have hinj : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro e1 h1' e2 h2' h
    have hs1 := (mem_filter.1 h1').2.1
    have hs2 := (mem_filter.1 h2').2.1
    rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2]
    exact congrArg (fun T => ∏ p ∈ T, p) h
  have h3 : ∑ e ∈ A, (e : ℝ) ^ (σ - 1) ≤ ∏ p ∈ Pr Z, (1 + (p : ℝ) ^ (σ - 1)) := by
    rw [Finset.sum_congr rfl h2, Finset.prod_one_add,
      ← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (p : ℝ) ^ (σ - 1)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hT
      obtain ⟨_, hZe, _⟩ := (mem_filter.1 he).2
      rw [Finset.mem_powerset]
      intro p hp
      exact mem_Pr.2 ⟨Nat.prime_of_mem_primeFactors hp, hZe p hp⟩
    · intro T _ _
      exact Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h4 : ∀ p ∈ Pr Z, 1 + (p : ℝ) ^ (σ - 1) ≤ 1 + Real.exp 1 / p := by
    intro p hp
    obtain ⟨hpr, hpZ⟩ := mem_Pr.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    rw [Real.rpow_sub_one hp0.ne', Real.rpow_def_of_pos hp0]
    have : Real.log p * σ ≤ 1 := by
      rw [hσdef, mul_one_div, div_le_one hlZ]; exact Real.log_le_log hp0 hpZ
    gcongr
  calc ∑ e ∈ A, (1 : ℝ) / e ≤ ∑ e ∈ A, E ^ (-σ) * (e : ℝ) ^ (σ - 1) := Finset.sum_le_sum h1
    _ = E ^ (-σ) * ∑ e ∈ A, (e : ℝ) ^ (σ - 1) := by rw [Finset.mul_sum]
    _ ≤ E ^ (-σ) * ∏ p ∈ Pr Z, (1 + (p : ℝ) ^ (σ - 1)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hE.le _)
    _ ≤ E ^ (-σ) * ∏ p ∈ Pr Z, (1 + Real.exp 1 / p) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hE.le _)
        apply Finset.prod_le_prod₀ _ h4
        intro p _; positivity

/-- `∑_{m ≤ T} τ(m) ≤ T (1 + log T)`, as `∑ (ζ * ζ)`. -/
theorem sum_zeta_zeta_le (T : ℕ) :
    ∑ m ∈ Ioc 0 T, (((ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m ≤ T * (1 + Real.log T) := by
  rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  have h1 : ∀ m ∈ Ioc 0 T, ((ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m * ((T / m : ℕ) : ℝ)
      ≤ (T : ℝ) * (1 / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Ioc.1 hm).1; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hm0]
    push_cast
    rw [one_mul, mul_one_div]
    exact Nat.cast_div_le
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  have : ∑ m ∈ Ioc 0 T, (1 : ℝ) / m = (harmonic T : ℝ) := by
    have hI : Icc 1 T = Ioc 0 T := by ext m; simp only [mem_Icc, mem_Ioc]; omega
    rw [harmonic_eq_sum_Icc, hI]
    push_cast
    simp [one_div]
  rw [this]
  exact harmonic_le_one_add_log T

/-- The divisor count: `∑_{n ≤ N} ∑_{d ∣ n} #{e ∣ d : S e} ≤ N (1 + log N) ∑_{e ≤ N, S e} 1/e`. -/
theorem count_bound (S : ℕ → Prop) [DecidablePred S] (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, (((d.divisors.filter S).card : ℕ) : ℝ) ≤
      N * (1 + Real.log N) * ∑ e ∈ (Ioc 0 N).filter S, (1 : ℝ) / e := by
  classical
  let fS : ArithmeticFunction ℝ := ⟨fun e => if e ≠ 0 ∧ S e then 1 else 0, by simp⟩
  have hfS : ∀ e, fS e = if e ≠ 0 ∧ S e then 1 else 0 := fun e => rfl
  have hz : ∀ d, (((d.divisors.filter S).card : ℕ) : ℝ) =
      (fS * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) d := by
    intro d
    rw [ArithmeticFunction.coe_mul_zeta_apply, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hi)
    rw [hfS]
    by_cases h : S i
    · rw [if_pos h, if_pos ⟨hi0, h⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.2)]
  have hz2 : ∀ n, ∑ d ∈ n.divisors, (((d.divisors.filter S).card : ℕ) : ℝ) =
      (fS * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n := by
    intro n
    rw [← mul_assoc, ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl (fun d _ => hz d)
  rw [Finset.sum_congr rfl (fun n _ => hz2 n), ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  have hN : (0 : ℝ) ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ N := by exact_mod_cast h
      have := Real.log_nonneg this; linarith
  have h1 : ∀ e ∈ Ioc 0 N, fS e * ∑ m ∈ Ioc 0 (N / e),
      (((ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m ≤
      (if S e then (N : ℝ) * (1 + Real.log N) * (1 / e) else 0) := by
    intro e he
    have he0 : e ≠ 0 := by have := (mem_Ioc.1 he).1; omega
    rw [hfS]
    by_cases h : S e
    · rw [if_pos ⟨he0, h⟩, if_pos h, one_mul]
      refine (sum_zeta_zeta_le (N / e)).trans ?_
      have hd : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / e := Nat.cast_div_le
      have hlog : Real.log ((N / e : ℕ) : ℝ) ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos (N / e) with h0 | h0
        · rw [h0]; simp
          rcases Nat.eq_zero_or_pos N with h' | h'
          · subst h'; simp
          · exact Real.log_nonneg (by exact_mod_cast h')
        · apply Real.log_le_log (by exact_mod_cast h0)
          exact_mod_cast Nat.div_le_self N e
      calc ((N / e : ℕ) : ℝ) * (1 + Real.log ((N / e : ℕ) : ℝ))
          ≤ ((N : ℝ) / e) * (1 + Real.log N) := by
            apply mul_le_mul hd (by linarith) _ (by positivity)
            have : (0 : ℝ) ≤ ((N / e : ℕ) : ℝ) := Nat.cast_nonneg _
            rcases Nat.eq_zero_or_pos (N / e) with h0 | h0
            · rw [h0]; simp
            · have : (1 : ℝ) ≤ ((N / e : ℕ) : ℝ) := by exact_mod_cast h0
              have := Real.log_nonneg this; linarith
        _ = (N : ℝ) * (1 + Real.log N) * (1 / e) := by ring
    · rw [if_neg (fun h' => h h'.2), if_neg h, zero_mul]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]

end Trunc1085
