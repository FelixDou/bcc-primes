import Mathlib

/-!
# Primes in arithmetic progressions, from a bound for twisted sums of the von Mangoldt function

`PsiNP` is the hypothesis: for every non-principal Dirichlet character `χ` modulo `q` (conductor `≠ 1`),
`|∑_{n ≤ x} χ(n) Λ(n)| ≤ C q x (log x)^{-A}`. `APBody` is the conclusion, in the weighted form
`θ(y; d, r) = θ_d(y)/φ(d) + O(d y (log y)^{-A})` for every modulus `d ≥ 1`, every class `r` coprime to `d` and every
real `y ≥ 2`, where `θ_d(y)` is the sum of `log p` over the primes `p ≤ y` that do not divide `d`.
-/

namespace PrimesAPJob

open Finset

/-- Hypothesis: sums of the von Mangoldt function twisted by a non-principal Dirichlet character. -/
def PsiNP : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
    χ.conductor ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
        C * (q : ℝ) * x * Real.log x ^ (-A)

/-- `θ(y; d, r)`: the sum of `log p` over the primes `p ≤ y` with `p ≡ r (mod d)`. -/
noncomputable def thetaAP (d r : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = r % d), Real.log (p : ℝ)

/-- `θ_d(y)`: the sum of `log p` over the primes `p ≤ y` that do not divide `d`. -/
noncomputable def thetaCop (d : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ d), Real.log (p : ℝ)

/-- Primes in progressions with a saving of any power of `log y`, uniformly in the modulus. -/
def APBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d → ∀ y : ℝ, 2 ≤ y →
    |thetaAP d r y - thetaCop d y / (d.totient : ℝ)| ≤ C * (d : ℝ) * y * Real.log y ^ (-A)

/-- A uniform elementary absorption bound; the constant depends only on the exponent. -/
lemma sqrt_absorb (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, 2 ≤ y →
      Real.sqrt y ≤ K * y * Real.log y ^ (-A) := by
  let ε : ℝ := 1 / (2 * A)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨(ε ^ A)⁻¹, by positivity, ?_⟩
  intro y hy
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hεA : ε * A = 1 / 2 := by dsimp [ε]; field_simp
  have hp : Real.log y ^ A ≤ Real.sqrt y / ε ^ A := by
    have h := Real.rpow_le_rpow hlog.le (Real.log_le_rpow_div hy0 hε) hA.le
    rw [Real.div_rpow (Real.rpow_nonneg hy0 _) hε.le, ← Real.rpow_mul hy0,
      hεA, ← Real.sqrt_eq_rpow] at h
    exact h
  have hm : Real.sqrt y * Real.log y ^ A ≤ y / ε ^ A := by
    calc
      _ ≤ Real.sqrt y * (Real.sqrt y / ε ^ A) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
      _ = y / ε ^ A := by rw [← mul_div_assoc, Real.mul_self_sqrt hy0]
  calc
    Real.sqrt y = (Real.sqrt y * Real.log y ^ A) / Real.log y ^ A := by
      rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlog _).ne']
    _ ≤ (y / ε ^ A) / Real.log y ^ A := div_le_div_of_nonneg_right hm (by positivity)
    _ = (ε ^ A)⁻¹ * y * Real.log y ^ (-A) := by
      rw [Real.rpow_neg hlog.le]; ring

/-- Passing from Mangoldt sums to prime sums costs at most the Chebyshev difference. -/
lemma twist_prime_error (d : ℕ) (χ : DirichletCharacter ℂ d) (y : ℝ) :
    ‖(∑ n ∈ Icc 1 ⌊y⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) -
      (∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ))‖ ≤
        Chebyshev.psi y - Chebyshev.theta y := by
  classical
  have hs : Ioc 0 ⌊y⌋₊ = Icc 1 ⌊y⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, hs, sum_filter, sum_filter,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  by_cases hp : n.Prime
  · simp only [hp, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self,
      norm_zero, ite_false, not_true_eq_false, le_refl]
  · simp only [hp, ite_false, sub_zero, not_false_eq_true, ite_true, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
    exact mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      (χ.norm_le_one _)

/-- Orthogonality converts a uniform bound for non-principal twists into a residue-class bound. -/
lemma character_average_bound (d r : ℕ) (hd : 1 ≤ d) (hr : Nat.Coprime r d)
    (s : Finset ℕ) (a : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ s, χ n * (a n : ℂ)‖ ≤ B) :
    |(∑ n ∈ s.filter (fun n => n % d = r % d), a n) -
      (∑ n ∈ s.filter (fun n => Nat.Coprime n d), a n) / (d.totient : ℝ)| ≤ B := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hu : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hr
  have huinv : IsUnit ((r : ZMod d)⁻¹) := by
    rw [← hu.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  have hφ : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hφC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  let T : DirichletCharacter ℂ d → ℂ := fun χ => ∑ n ∈ s, χ n * (a n : ℂ)
  have hprincipal : T 1 = ((∑ n ∈ s.filter (fun n => Nat.Coprime n d), a n : ℝ) : ℂ) := by
    dsimp [T]
    push_cast
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hc : Nat.Coprime n d
    · rw [ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hc), one_mul]
    · rw [ite_eq_right hc, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n d).mp hc),
        zero_mul]
  have htotal : (∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d)⁻¹ * T χ) =
      (d.totient : ℂ) * ((∑ n ∈ s.filter (fun n => n % d = r % d), a n : ℝ) : ℂ) := by
    dsimp [T]
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    push_cast
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro n _
    have he : (r : ZMod d) = (n : ZMod d) ↔ n % d = r % d := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact eq_comm
    by_cases hn : n % d = r % d <;> simp [he, hn]
  have hmain : (d.totient : ℂ) *
      (((∑ n ∈ s.filter (fun n => n % d = r % d), a n) -
        (∑ n ∈ s.filter (fun n => Nat.Coprime n d), a n) / (d.totient : ℝ) : ℝ) : ℂ) =
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)), χ (r : ZMod d)⁻¹ * T χ := by
    rw [sum_erase_eq_sub (mem_univ _), htotal, MulChar.one_apply huinv, one_mul,
      hprincipal]
    push_cast
    field_simp
  have hcardle : (univ.erase (1 : DirichletCharacter ℂ d)).card ≤ d.totient := by
    simpa only [card_univ, hcard] using
      (card_erase_le (s := (univ : Finset (DirichletCharacter ℂ d))) (a := 1))
  have hnorm : ‖∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)),
      χ (r : ZMod d)⁻¹ * T χ‖ ≤ (d.totient : ℝ) * B := by
    calc
      _ ≤ ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)),
          ‖χ (r : ZMod d)⁻¹ * T χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (univ.erase (1 : DirichletCharacter ℂ d)), B := by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
          (ht χ (mem_erase.mp hχ).1)
      _ = ((univ.erase (1 : DirichletCharacter ℂ d)).card : ℝ) * B := by simp
      _ ≤ (d.totient : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardle) hB
  rw [← hmain, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact (mul_le_mul_iff_right₀ hφ).mp (by simpa only [mul_comm] using hnorm)

theorem apBody : PsiNP → APBody := by
  intro h A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨H, hH0, hH⟩ := sqrt_absorb A hA
  refine ⟨max C 0 + max K 0 * H, ?_⟩
  intro d r hd hr y hy
  have : NeZero d := ⟨by omega⟩
  have hy0 : 0 ≤ y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  let scale : ℝ := (d : ℝ) * y * Real.log y ^ (-A)
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hscale1 : y * Real.log y ^ (-A) ≤ scale := by
    calc
      _ = 1 * (y * Real.log y ^ (-A)) := (one_mul _).symm
      _ ≤ (d : ℝ) * (y * Real.log y ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
      _ = scale := by dsimp [scale]; ring
  have hE : Chebyshev.psi y - Chebyshev.theta y ≤ (max K 0 * H) * scale := by
    calc
      _ ≤ K * Real.sqrt y := hK y
      _ ≤ max K 0 * Real.sqrt y :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max K 0 * (H * y * Real.log y ^ (-A)) :=
        mul_le_mul_of_nonneg_left (hH y hy) (le_max_right _ _)
      _ = (max K 0 * H) * (y * Real.log y ^ (-A)) := by ring
      _ ≤ (max K 0 * H) * scale :=
        mul_le_mul_of_nonneg_left hscale1 (by positivity)
  have htw : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (Real.log (p : ℝ) : ℂ)‖ ≤
        (max C 0 + max K 0 * H) * scale := by
    intro χ hχ
    let M : ℂ := ∑ n ∈ Icc 1 ⌊y⌋₊,
      χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
    let P : ℂ := ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime,
      χ p * (Real.log (p : ℝ) : ℂ)
    have hM : ‖M‖ ≤ max C 0 * scale := by
      calc
        _ ≤ C * scale := by
          simpa only [M, scale, mul_assoc] using
            hC d χ hd (fun hc => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc)) y hy
        _ ≤ max C 0 * scale :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hscale
    have hMP : ‖M - P‖ ≤ (max K 0 * H) * scale :=
      (twist_prime_error d χ y).trans hE
    have htri : ‖P‖ ≤ ‖M‖ + ‖M - P‖ := by
      calc
        ‖P‖ = ‖M - (M - P)‖ := by congr 1; abel
        _ ≤ ‖M‖ + ‖M - P‖ := norm_sub_le _ _
    exact htri.trans ((add_le_add hM hMP).trans_eq (by ring))
  have havg := character_average_bound d r hd hr ((Icc 1 ⌊y⌋₊).filter Nat.Prime)
    (fun p => Real.log (p : ℝ)) ((max C 0 + max K 0 * H) * scale) (by positivity) htw
  have hcop : ((Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p => Nat.Coprime p d) =
      (Icc 1 ⌊y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ d) := by
    rw [filter_filter]
    apply filter_congr
    intro p _
    exact and_congr_right fun hp => hp.coprime_iff_not_dvd
  rw [hcop, filter_filter] at havg
  simpa only [thetaAP, thetaCop, scale, mul_assoc] using havg

/-- Pins: the upper end `p ≤ y` is included; the class is a class modulo `d`; `θ_d` drops the primes of `d`. -/
theorem theta_pin :
    thetaAP 4 3 11 = Real.log 3 + Real.log 7 + Real.log 11 ∧
    thetaAP 4 7 (21 / 2) = Real.log 3 + Real.log 7 ∧
    thetaAP 1 0 3 = Real.log 2 + Real.log 3 ∧
    thetaCop 6 7 = Real.log 5 + Real.log 7 ∧
    thetaCop 1 3 = Real.log 2 + Real.log 3 := by
  have h11 : (Icc 1 11).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 % 4) =
      {3, 7, 11} := by decide
  have h10 : (Icc 1 10).filter (fun p : ℕ => p.Prime ∧ p % 4 = 7 % 4) =
      {3, 7} := by decide
  have h3 : (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ p % 1 = 0 % 1) =
      {2, 3} := by decide
  have hc7 : (Icc 1 7).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 6) =
      {5, 7} := by decide
  have hc3 : (Icc 1 3).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 1) =
      {2, 3} := by decide
  have hf : ⌊(21 / 2 : ℝ)⌋₊ = 10 := by
    apply Nat.floor_eq_iff (by norm_num) |>.2
    norm_num
  simp only [thetaAP, thetaCop, hf,
    show ⌊(11 : ℝ)⌋₊ = 11 by norm_num,
    show ⌊(3 : ℝ)⌋₊ = 3 by norm_num,
    show ⌊(7 : ℝ)⌋₊ = 7 by norm_num,
    h11, h10, h3, hc7, hc3]
  norm_num [Finset.sum_insert, Finset.sum_singleton, add_assoc]

end PrimesAPJob
