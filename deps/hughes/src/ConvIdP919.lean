import RoughPlan

/-!
Probe: `RoughPlan.UPins → RoughPlan.ConvId` (node n27 from node n26), to measure its Lean price.
Not a gate submission. Uses UPins only through its frozen statement.
-/

open Finset

namespace P919C

/-! ## ConvId -/

/-- `u` as an arithmetic function -/
noncomputable def UA (Z : ℝ) (N : ℕ) : ArithmeticFunction ℝ := ⟨RoughPlan.u Z N, by simp [RoughPlan.u]⟩

/-- `g(n) = μ(n)/n` -/
noncomputable def GA : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ), by simp⟩

/-- `f(d) = [(d,N)=1] R_Z(d) μ(d)/φ(d)` -/
noncomputable def FA (Z : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if Nat.Coprime d N then
      ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) else 0, by simp⟩

/-- `u(v) log v` -/
noncomputable def ULA (Z : ℝ) (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun v => RoughPlan.u Z N v * Real.log v, by simp⟩

/-- `g(n) log n` -/
noncomputable def GLA : ArithmeticFunction ℝ :=
  ⟨fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * Real.log n, by simp⟩

@[simp] lemma UA_apply (Z : ℝ) (N v : ℕ) : UA Z N v = RoughPlan.u Z N v := rfl
@[simp] lemma GA_apply (n : ℕ) : GA n = ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := rfl
@[simp] lemma ULA_apply (Z : ℝ) (N v : ℕ) : ULA Z N v = RoughPlan.u Z N v * Real.log v := rfl
@[simp] lemma GLA_apply (n : ℕ) :
    GLA n = ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * Real.log n := rfl
lemma FA_apply (Z : ℝ) (N d : ℕ) : FA Z N d = if Nat.Coprime d N then
      ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) else 0 := rfl

lemma UA_mult (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) : (UA Z N).IsMultiplicative :=
  ⟨by simp [(hU.1 Z N).2], fun {m n} hmn => by simp [hU.2.2.1 Z N m n hmn]⟩

lemma GA_mult : GA.IsMultiplicative := by
  refine ⟨by simp, fun {m n} hmn => ?_⟩
  simp only [GA_apply, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
    Int.cast_mul, Nat.cast_mul]
  rw [mul_div_mul_comm]

lemma RZ_mul (Z : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    ArcsMS.RZ Z (m * n) = ArcsMS.RZ Z m * ArcsMS.RZ Z n := by
  unfold ArcsMS.RZ
  rw [Nat.Coprime.primeFactors_mul hmn]
  by_cases h1 : ∀ p ∈ m.primeFactors, Z < (p : ℝ)
  · by_cases h2 : ∀ p ∈ n.primeFactors, Z < (p : ℝ)
    · rw [if_pos (Finset.forall_mem_union.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (Finset.forall_mem_union.1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (Finset.forall_mem_union.1 h).1), if_neg h1, zero_mul]

lemma FA_mult (Z : ℝ) (N : ℕ) : (FA Z N).IsMultiplicative := by
  refine ⟨by simp [FA_apply, ArcsMS.RZ], fun {m n} hmn => ?_⟩
  simp only [FA_apply]
  rw [RZ_mul Z hmn, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
    Nat.totient_mul hmn]
  by_cases hm : Nat.Coprime m N
  · by_cases hn : Nat.Coprime n N
    · rw [if_pos (Nat.coprime_mul_iff_left.2 ⟨hm, hn⟩), if_pos hm, if_pos hn]
      push_cast
      ring
    · rw [if_neg (fun h => hn (Nat.coprime_mul_iff_left.1 h).2), if_neg hn, mul_zero]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.1 h).1), if_neg hm, zero_mul]

/-- the convolution at a prime power of exponent `m + 1` -/
lemma UG_pp (Z : ℝ) (N p m : ℕ) (hp : p.Prime) :
    (UA Z N * GA) (p ^ (m + 1)) =
      RoughPlan.u Z N (p ^ (m + 1)) - RoughPlan.u Z N (p ^ m) / p := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => UA Z N a * GA b), Nat.sum_divisors_prime_pow hp,
    sum_range_succ, sum_range_succ, sum_eq_zero]
  · have h1 : p ^ (m + 1) / p ^ m = p := by
      rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]
    have h2 : p ^ (m + 1) / p ^ (m + 1) = 1 := Nat.div_self (pow_pos hp.pos _)
    rw [h1, h2]
    simp [ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro i hi
    rw [mem_range] at hi
    have hdiv : p ^ (m + 1) / p ^ i = p ^ (m + 1 - i) := Nat.pow_div (by omega) hp.pos
    have hj : m + 1 - i ≠ 1 := by omega
    have hj0 : m + 1 - i ≠ 0 := by omega
    rw [hdiv, GA_apply, ArithmeticFunction.moebius_apply_prime_pow hp hj0, if_neg hj]
    simp

/-- the local identity `f(p^k) = (u * g)(p^k)` -/
lemma local_pp (hU : RoughPlan.UPins) (Z : ℝ) (N p k : ℕ) (hp : p.Prime) :
    FA Z N (p ^ k) = (UA Z N * GA) (p ^ k) := by
  rcases k with _ | m
  · simp [(FA_mult Z N).map_one, ((UA_mult hU Z N).mul GA_mult).map_one]
  rw [UG_pp Z N p m hp, hU.2.1 Z N p (m + 1) hp (by omega)]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hmem : p ∈ (p ^ (m + 1)).primeFactors := by
    rw [Nat.primeFactors_prime_pow (by omega) hp]; exact mem_singleton_self p
  by_cases hT : (p : ℝ) ≤ Z ∨ p ∣ N
  · have hF : FA Z N (p ^ (m + 1)) = 0 := by
      rw [FA_apply]
      split_ifs with hc
      · rcases hT with hZ | hN
        · have hR : ArcsMS.RZ Z (p ^ (m + 1)) = 0 := by
            unfold ArcsMS.RZ
            rw [if_neg]
            intro h
            exact absurd (h p hmem) (not_lt.2 hZ)
          rw [hR, zero_mul, zero_div]
        · exact absurd hN ((Nat.Prime.coprime_iff_not_dvd hp).1
            (Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hc))
      · rfl
    have hu : RoughPlan.u Z N (p ^ m) = ((p : ℝ) ^ m)⁻¹ := by
      rcases m with _ | m
      · simp [(hU.1 Z N).2]
      · rw [hU.2.1 Z N p (m + 1) hp (by omega)]; simp [hT]
    rw [hF, hu, if_pos hT]
    field_simp
    ring
  · have hZ : Z < (p : ℝ) := by push_neg at hT; exact hT.1
    have hN : ¬ p ∣ N := by push_neg at hT; exact hT.2
    have hc : Nat.Coprime (p ^ (m + 1)) N :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
    have hR : ArcsMS.RZ Z (p ^ (m + 1)) = 1 := by
      unfold ArcsMS.RZ
      rw [if_pos]
      intro q hq
      rw [Nat.primeFactors_prime_pow (by omega) hp, mem_singleton] at hq
      rw [hq]; exact hZ
    rw [FA_apply, if_pos hc, hR, Nat.totient_prime_pow hp (by omega),
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    rw [if_neg hT]
    rcases m with _ | m
    · rw [if_pos rfl]
      simp only [zero_add, pow_zero, pow_one, Nat.sub_self, one_mul, (hU.1 Z N).2, Int.cast_neg, Int.cast_one]
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      field_simp
      ring
    · rw [hU.2.1 Z N p (m + 1) hp (by omega), if_neg (by omega : m + 1 + 1 ≠ 1)]
      simp only [if_neg hT, Int.cast_zero, mul_zero, zero_div]
      rw [pow_succ (p : ℝ) (m + 1)]
      field_simp
      ring

theorem FA_eq (hU : RoughPlan.UPins) (Z : ℝ) (N : ℕ) : FA Z N = UA Z N * GA :=
  (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (FA_mult Z N) _
    ((UA_mult hU Z N).mul GA_mult)).2 fun p k hp => local_pp hU Z N p k hp

lemma Icc_one (M : ℕ) : Icc 1 M = Ioc 0 M := by ext; simp; omega

theorem conv1 (hU : RoughPlan.UPins) (U Z : ℝ) (N : ℕ) :
    ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) =
      ∑ v ∈ Icc 1 ⌊U⌋₊, RoughPlan.u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
  rw [sum_filter, sum_congr rfl fun d _ => (FA_apply Z N d).symm, Icc_one, FA_eq hU,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.floor_div_natCast, Icc_one]
  simp

/-- `f(d) log d = ((u log) * g)(d) + (u * (g log))(d)` -/
lemma FL_eq (hU : RoughPlan.UPins) (Z : ℝ) (N d : ℕ) :
    FA Z N d * Real.log d = (ULA Z N * GA) d + (UA Z N * GLA) d := by
  rw [FA_eq hU, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨hx, hd⟩ := hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hx ▸ hd)
  have h2 : x.2 ≠ 0 := right_ne_zero_of_mul (hx ▸ hd)
  rw [← hx, Nat.cast_mul, Real.log_mul (by exact_mod_cast h1) (by exact_mod_cast h2)]
  simp only [UA_apply, GA_apply, ULA_apply, GLA_apply]
  ring

theorem conv2 (hU : RoughPlan.UPins) (U Z : ℝ) (N : ℕ) :
    -∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ) =
      -∑ v ∈ Icc 1 ⌊U⌋₊, RoughPlan.u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ) := by
  congr 1
  have hL : ∀ d : ℕ, (if Nat.Coprime d N then
      ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ)
        else 0) = (ULA Z N * GA) d + (UA Z N * GLA) d := by
    intro d
    rw [← FL_eq hU, FA_apply]
    split_ifs <;> ring
  rw [sum_filter, sum_congr rfl fun d _ => hL d, sum_add_distrib, Icc_one,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.floor_div_natCast, Icc_one]
  simp only [ULA_apply, UA_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [GA_apply, GLA_apply]
  ring

/-- ConvId from UPins (to be submitted with `--uses n26`). -/
theorem convid_of (hU : RoughPlan.UPins) : RoughPlan.ConvId :=
  ⟨conv1 hU, conv2 hU, fun x κ N => conv1 hU _ _ _,
    fun x κ N => by unfold Rough.Esum; exact conv2 hU _ _ _⟩

end P919C
