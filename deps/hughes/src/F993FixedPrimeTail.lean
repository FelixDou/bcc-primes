import TypeIPieces972
noncomputable section
open Classical Finset Real
namespace F993FixedTail

theorem tau_prime_choose (k e p : ℕ) (hp : p.Prime) :
    TypeI.tau (k + 1) (p ^ e) = (e + k).choose k := by
  induction k generalizing e with
  | zero => simp [TypeI.tau, ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    have hs : ∀ n : ℕ, TypeI.tau (k + 1 + 1) n =
        ∑ d ∈ n.divisors, TypeI.tau (k + 1) d := by
      intro n
      unfold TypeI.tau
      rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
    rw [hs, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    simpa [Nat.add_assoc] using Nat.sum_range_add_choose e k

theorem prime_summable (p : ℕ) (hp : p.Prime) :
    Summable (fun e : ℕ => ‖(TypeI.tau 4 (p ^ e) : ℝ) *
      ((p ^ e : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))‖) := by
  let q : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs := summable_pow_mul_geometric_of_norm_lt_one 3 hqnorm
  have hshift : Summable (fun e : ℕ => ((e + 3 : ℕ) : ℝ) ^ 3 * q ^ (e + 3)) :=
    hs.comp_injective (fun a b hab => by omega)
  have hpoly : Summable (fun e : ℕ => ((e + 3 : ℕ) : ℝ) ^ 3 * q ^ e) := by
    have h := hshift.mul_right (q ^ 3)⁻¹
    convert h using 1
    funext e
    simp only [pow_add]
    field_simp
  apply Summable.of_nonneg_of_le (fun e => norm_nonneg _) _ hpoly
  intro e
  rw [Real.norm_of_nonneg (by positivity)]
  rw [show 4 = 3 + 1 from rfl, tau_prime_choose 3 e p hp]
  rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg p)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  exact_mod_cast Nat.choose_le_pow (e + 3) 3

theorem weight_hasSum (B : ℕ) :
    HasSum (fun n : Nat.factoredNumbers B.primeFactors =>
      (TypeI.tau 4 (n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      (∏ p ∈ B.primeFactors.filter Nat.Prime,
        ∑' e : ℕ, (TypeI.tau 4 (p ^ e) : ℝ) *
          ((p ^ e : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let f : ℕ → ℝ := fun n =>
    (TypeI.tau 4 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
  have ht1 : TypeI.tau 4 1 = 1 := by
    simpa using tau_prime_choose 3 0 2 Nat.prime_two
  have hf1 : f 1 = 1 := by simp [f, ht1]
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m * n) = f m * f n := by
    have ht : TypeI.tau 4 (m * n) = TypeI.tau 4 m * TypeI.tau 4 n :=
      (ArithmeticFunction.isMultiplicative_zeta.pow (k := 4)).map_mul_of_coprime h
    simp only [f, ht, Nat.cast_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => prime_summable _ hp) B.primeFactors).2

theorem supported_factored {B n : ℕ} (hB : 1 ≤ B)
    (h : CofTypeI959.supportedOn B n) : n ∈ Nat.factoredNumbers B.primeFactors := by
  have hn : n ≠ 0 := by have := h.1; omega
  rw [Nat.mem_factoredNumbers']
  intro p hp hpn
  exact Nat.mem_primeFactors.mpr ⟨hp,
    h.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩), by omega⟩

theorem finite_weight_le (B : ℕ) (hB : 1 ≤ B) (D : Finset ℕ)
    (hD : ∀ n ∈ D, CofTypeI959.supportedOn B n) :
    (∑ n ∈ D, (TypeI.tau 4 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      ∏ p ∈ B.primeFactors.filter Nat.Prime,
        ∑' e : ℕ, (TypeI.tau 4 (p ^ e) : ℝ) *
          ((p ^ e : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let lift : {n // n ∈ D} → Nat.factoredNumbers B.primeFactors :=
    fun n => ⟨n.val, supported_factored hB (hD n.val n.property)⟩
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun t : Nat.factoredNumbers B.primeFactors => t.val) hab
  have h := sum_le_hasSum (D.attach.image lift)
    (fun d _ => by positivity) (weight_hasSum B)
  rw [Finset.sum_image hinj.injOn] at h
  change (∑ n ∈ D.attach, (TypeI.tau 4 (n : ℕ) : ℝ) *
    ((n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ _ at h
  rw [Finset.sum_attach (f := fun n : ℕ => (TypeI.tau 4 n : ℝ) *
    (n : ℝ) ^ (-(1 / 2 : ℝ)))] at h
  exact h

theorem rankin_weight (Y d : ℝ) (hY : 0 < Y) (hd : Y < d) :
    1 / d ≤ Y ^ (-(1 / 2 : ℝ)) * d ^ (-(1 / 2 : ℝ)) := by
  have hd0 : 0 < d := hY.trans hd
  have hpow : Y ^ (1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hY.le hd.le (by norm_num)
  have hpos : 0 < Y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hY _
  have hratio : 1 ≤ Y ^ (-(1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hY.le]
    calc
      1 = (Y ^ (1 / 2 : ℝ))⁻¹ * Y ^ (1 / 2 : ℝ) :=
        (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hpos.le)
  calc
    1 / d ≤ (Y ^ (-(1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ)) / d :=
      div_le_div_of_nonneg_right hratio hd0.le
    _ = Y ^ (-(1 / 2 : ℝ)) * d ^ (-(1 / 2 : ℝ)) := by
      rw [show -(1 / 2 : ℝ) = -1 + 1 / 2 by norm_num,
        Real.rpow_add hd0, Real.rpow_neg_one]
      ring

theorem positive_cutoff_tail (B : ℕ) (hB : 1 ≤ B) :
    ∃ C : ℝ, ∀ Y T : ℝ, 0 < Y →
      ∑ n ∈ (Icc 1 ⌊T⌋₊).filter
        (fun n => CofTypeI959.supportedOn B n ∧ Y < (n : ℝ)),
        (TypeI.tau 4 n : ℝ) / n ≤ C * Y ^ (-(1 / 2 : ℝ)) := by
  classical
  let C : ℝ := ∏ p ∈ B.primeFactors.filter Nat.Prime,
    ∑' e : ℕ, (TypeI.tau 4 (p ^ e) : ℝ) *
      ((p ^ e : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
  refine ⟨C, ?_⟩
  intro Y T hY
  let D := (Icc 1 ⌊T⌋₊).filter (fun n => CofTypeI959.supportedOn B n ∧ Y < (n : ℝ))
  change (∑ n ∈ D, (TypeI.tau 4 n : ℝ) / n) ≤ C * Y ^ (-(1 / 2 : ℝ))
  have hw := finite_weight_le B hB D (fun n hn => (mem_filter.mp hn).2.1)
  calc
    _ ≤ ∑ n ∈ D, Y ^ (-(1 / 2 : ℝ)) *
        ((TypeI.tau 4 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      apply sum_le_sum
      intro n hn
      have h := mul_le_mul_of_nonneg_left
        (rankin_weight Y n (by linarith) (mem_filter.mp hn).2.2)
        (Nat.cast_nonneg (TypeI.tau 4 n))
      simpa only [div_eq_mul_inv, one_mul, mul_left_comm, mul_assoc] using h
    _ = Y ^ (-(1 / 2 : ℝ)) *
        ∑ n ∈ D, (TypeI.tau 4 n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [mul_sum]
    _ ≤ Y ^ (-(1 / 2 : ℝ)) * C :=
      mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (by linarith) _)
    _ = C * Y ^ (-(1 / 2 : ℝ)) := mul_comm _ _

theorem main : CofTypeICoarse959.FixedPrimeTail := by
  intro B hB
  obtain ⟨C, hC⟩ := positive_cutoff_tail B hB
  exact ⟨C, fun Y T hY => hC Y T (by linarith)⟩

end F993FixedTail
