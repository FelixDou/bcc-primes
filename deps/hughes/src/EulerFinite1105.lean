import Cof2VrB

namespace EulerFinite1105

open Finset Cof2Plan

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sum_divisors_dvd (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (r q : ℕ) (hr : r ≠ 0) (hq : q ≠ 0) (hcop : Nat.Coprime r q) :
    (∑ e ∈ (r * q).divisors.filter (fun e => r ∣ e), f e) =
      f r * ∑ d ∈ q.divisors, f d := by
  classical
  rw [mul_sum]
  symm
  refine sum_bij (fun d _ => r * d) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hd), mul_ne_zero hr hq⟩, dvd_mul_right r d⟩
  · intro d hd e he hde
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) hde
  · intro e he
    rcases mem_filter.mp he with ⟨he, hre⟩
    obtain ⟨d, rfl⟩ := hre
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, hq⟩, rfl⟩
    exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hr)).mp (Nat.dvd_of_mem_divisors he)
  · intro d hd
    exact (hf.map_mul_of_coprime (hcop.of_dvd_right (Nat.dvd_of_mem_divisors hd))).symm

theorem masked_multiplicative (M N : ℕ) :
    ArithmeticFunction.IsMultiplicative
      (⟨(fun e => if Nat.Coprime e M ∧ Nat.Coprime e N then mu e / (e.totient : ℝ) else 0),
        by simp [mu]⟩ : ArithmeticFunction ℝ) := by
  classical
  constructor
  · simp [mu]
  · intro a b hab
    change (if Nat.Coprime (a * b) M ∧ Nat.Coprime (a * b) N then
        mu (a * b) / ((a * b).totient : ℝ) else 0) =
      (if Nat.Coprime a M ∧ Nat.Coprime a N then mu a / (a.totient : ℝ) else 0) *
        (if Nat.Coprime b M ∧ Nat.Coprime b N then mu b / (b.totient : ℝ) else 0)
    have hmu : mu (a * b) = mu a * mu b := by
      dsimp [mu]
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
    rw [hmu, Nat.totient_mul hab, Nat.cast_mul]
    simp only [Nat.coprime_mul_iff_left]
    split_ifs <;> simp_all [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem primorial_divisor_identity (s : ℝ) (M N r : ℕ) (hr : r ≠ 0)
    (hrP : r ∣ primorial ⌊s⌋₊) :
    (∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
      (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)) =
      (if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
      ∏ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0)) := by
  classical
  let P : ℕ := primorial ⌊s⌋₊
  let q : ℕ := P / r
  let f : ArithmeticFunction ℝ := ⟨fun e =>
    if Nat.Coprime e M ∧ Nat.Coprime e N then mu e / (e.totient : ℝ) else 0, by simp [mu]⟩
  have hf : f.IsMultiplicative := masked_multiplicative M N
  have hP0 : P ≠ 0 := primorial_ne_zero _
  have hfactor : r * q = P := Nat.mul_div_cancel' hrP
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hfactor; exact hP0 hfactor.symm
  have hPsf : Squarefree P := squarefree_primorial _
  have hrsf : Squarefree (r * q) := hfactor ▸ hPsf
  have hcop : Nat.Coprime r q := Nat.coprime_of_squarefree_mul hrsf
  have hqsf : Squarefree q := hPsf.squarefree_of_dvd ⟨r, by simpa [mul_comm] using hfactor.symm⟩
  have hsum := sum_divisors_dvd f hf r q hr hq0 hcop
  rw [hfactor, ← hf.prodPrimeFactors_one_add_of_squarefree hqsf] at hsum
  calc
    _ = ∑ e ∈ P.divisors.filter (fun e => r ∣ e), f e := by
      simp only [sum_filter, f, ArithmeticFunction.coe_mk]
      apply sum_congr rfl
      intro e he
      split_ifs <;> simp_all
    _ = _ := hsum

theorem product_variation {ι : Type*} (s : Finset ι) (f : ι → ℝ) (H C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ t ⊆ s, |H * ∏ p ∈ t, f p| ≤ C) :
    |H * ∏ p ∈ s, f p - H| ≤ C * ∑ p ∈ s, |f p - 1| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have ih' := ih (fun t ht => hbound t (ht.trans (subset_insert _ _)))
    have hs := hbound s (subset_insert _ _)
    rw [prod_insert hp, sum_insert hp]
    calc
      _ = |(H * ∏ q ∈ s, f q) * (f p - 1) + (H * ∏ q ∈ s, f q - H)| := by congr 1; ring
      _ ≤ |(H * ∏ q ∈ s, f q) * (f p - 1)| + |H * ∏ q ∈ s, f q - H| := abs_add_le _ _
      _ ≤ C * |f p - 1| + C * ∑ q ∈ s, |f q - 1| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) ih'
      _ = _ := by ring

theorem reciprocal_square_tail (w : ℝ) (hw : 2 ≤ w) (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, w < (p : ℝ) ∧ p ≤ n) :
    ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / w := by
  let k : ℕ := ⌊w⌋₊
  have hk1 : 1 ≤ k := (Nat.one_le_floor_iff w).mpr (by linarith)
  have hk0 : k ≠ 0 := by omega
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkw : w / 2 ≤ (k : ℝ) := by
    have ht := Nat.lt_floor_add_one w
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp [k]
    dsimp [k] at hkR
    linarith
  calc
    _ = ∑ p ∈ s, ((p : ℝ) ^ 2)⁻¹ := by simp only [one_div]
    _ ≤ ∑ p ∈ Ioc k (max k n), ((p : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : (0 : ℝ) ≤ w)).mpr (hs p hp).1,
          (hs p hp).2.trans (le_max_right _ _)⟩
      · intro p hp hnot
        positivity
    _ ≤ (k : ℝ)⁻¹ - ((max k n : ℕ) : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub hk0 (le_max_left _ _)
    _ ≤ 1 / (k : ℝ) := by simp only [one_div]; have h := inv_nonneg.mpr (Nat.cast_nonneg (max k n) : (0 : ℝ) ≤ _); linarith
    _ ≤ 2 / w := by
      calc
        _ ≤ 1 / (w / 2) := one_div_le_one_div_of_le (by linarith) hkw
        _ = 2 / w := by ring

theorem local_decrement (p : ℝ) (hp : 2 ≤ p) :
    |p * (p - 2) / (p - 1) ^ 2 - 1| ≤ 4 / p ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have heq : p * (p - 2) / (p - 1) ^ 2 - 1 = -(1 / (p - 1) ^ 2) := by
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (p - 1) ^ 2) (by positivity : (0 : ℝ) < p ^ 2)).mpr
  nlinarith

theorem local_increment (p : ℝ) (hp : 2 ≤ p) : |p / (p - 1) - 1| ≤ 2 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have heq : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  rw [heq, abs_of_nonneg (by positivity)]
  apply (div_le_div_iff₀ hp1 hp0).mpr
  nlinarith

theorem first_bound (s : ℝ) (M N r : ℕ) (hM : 2 ∣ M) (hr : 1 ≤ r) :
    |∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
      (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)| ≤
        1 / (r.totient : ℝ) := by
  classical
  by_cases hrP : r ∣ primorial ⌊s⌋₊
  · rw [primorial_divisor_identity s M N r (by omega) hrP, abs_mul]
    have hfactor : ∀ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        |1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0)| ≤ 1 := by
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      by_cases h : Nat.Coprime p M ∧ Nat.Coprime p N
      · rw [if_pos h]
        have hp2 : p ≠ 2 := by
          intro hh
          subst p
          exact (Nat.prime_two.coprime_iff_not_dvd.mp h.1) hM
        have hp3 : 3 ≤ p := by have := hpprime.two_le; omega
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have heq : mu p / (p.totient : ℝ) = -(1 / ((p : ℝ) - 1)) := by
          simp [mu, ArithmeticFunction.moebius_apply_prime hpprime, Nat.totient_prime hpprime,
            Nat.cast_sub hpprime.one_le, div_eq_mul_inv]
        rw [heq]
        have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hle : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
          apply (div_le_one hpos).mpr
          linarith
        rw [abs_of_nonneg (by linarith)]
        have hnonneg : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
        linarith
      · simp only [if_neg h, add_zero, abs_one, le_refl]
    have hprod : |∏ p ∈ (primorial ⌊s⌋₊ / r).primeFactors,
        (1 + (if Nat.Coprime p M ∧ Nat.Coprime p N then mu p / (p.totient : ℝ) else 0))| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) hfactor
    have hcoef : |if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0| ≤
        1 / (r.totient : ℝ) := by
      split_ifs
      · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (r.totient : ℝ) from Nat.cast_nonneg _)]
        apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        dsimp [mu]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      · simp only [abs_zero]
        positivity
    calc
      _ ≤ (1 / (r.totient : ℝ)) * 1 := mul_le_mul hcoef hprod (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  · have hz : (∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
        (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)) = 0 := by
      apply sum_eq_zero
      intro e he
      have hh := mem_filter.mp he
      exact False.elim (hrP (hh.2.2.1.trans (Nat.dvd_of_mem_divisors hh.1)))
    rw [hz, abs_zero]
    positivity


end EulerFinite1105
