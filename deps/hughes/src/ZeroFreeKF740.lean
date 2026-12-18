import MsInvLParts

/-!
# ZeroFreeKF (n75, the paper line 859) through the gate. unit.

`KhaleZF → ∀ X q [NeZero q] χ s, 1 - dlt q X ≤ Re s → 10 ≤ |Im s| → |Im s| ≤ 3X → L(s, χ) ≠ 0`.

Proof. Put `t = Im s`, `σ = Re s`, so `s = σ + t i`. The heights give `10 ≤ |t| ≤ 3X`. Write
`P(a) = (log a)^{2/3} (log log a)^{1/3}`. For `a ≥ 10`, `log a > 1` and `log log a > 0`, so `P(a) ≥ 0`, and
`P` is increasing on `[10, ∞)` (both factors are, with nonnegative bases). Hence for `q' ≥ 3` with
`log q' ≤ log (q + 2)`, Khale's denominator `K = 10.5 log q' + 61.5 P(|t|)` is positive and at most
`D = 10.5 log (q + 2) + 61.5 P(3X) = 1/dlt q X`, so `1 - 1/K ≤ 1 - 1/D ≤ σ` (`khale_lower`).

* `q ≥ 3`: `KhaleZF` at `(q, χ, σ, t)`.
* `q ≤ 2`: `KhaleZF` at the principal character mod 3 (`log 3 ≤ log (q + 2)`) gives
 `L(s, 1 mod 3) ≠ 0`; Mathlib's `LFunctionTrivChar_eq_mul_riemannZeta` (`s ≠ 1` as `|t| ≥ 10`) says it is
 `(1 - 3^{-s}) ζ(s)`, so `ζ(s) ≠ 0`.
 - `q = 1`: `L(s, χ) = ζ(s)` (`LFunction_modOne_eq`).
 - `q = 2`: the only character mod 2 is `1` (the only unit of `ZMod 2` is `1`), and
 `L(s, 1 mod 2) = (1 - 2^{-s}) ζ(s)`. Here `σ ≥ 1 - dlt q X > 0` (`dlt q X < 1`), so
 `‖2^{-s}‖ = 2^{-σ} < 1` and `1 - 2^{-s} ≠ 0`.
-/

namespace ZeroFreeKF740

open ArcsMS ArcsMSCore Complex

lemma c105 : (10.5 : ℝ) = 21 / 2 := by norm_num

lemma c615 : (61.5 : ℝ) = 123 / 2 := by norm_num

lemma one_lt_log_ten : 1 < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- `1 < log a` for `a ≥ 10`. -/
lemma one_lt_log_of_ten_le {a : ℝ} (ha : 10 ≤ a) : 1 < Real.log a :=
  lt_of_lt_of_le one_lt_log_ten (Real.log_le_log (by norm_num) ha)

/-- The height part of Khale's denominator is nonnegative on `[10, ∞)`. -/
lemma hpart_nonneg {a : ℝ} (ha : 10 ≤ a) :
    0 ≤ Real.log a ^ (2 / 3 : ℝ) * Real.log (Real.log a) ^ (1 / 3 : ℝ) := by
  have h1 : 1 < Real.log a := one_lt_log_of_ten_le ha
  have h2 : 0 < Real.log (Real.log a) := Real.log_pos h1
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h2.le _)

/-- The height part of Khale's denominator is increasing on `[10, ∞)`. -/
lemma hpart_mono {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    Real.log a ^ (2 / 3 : ℝ) * Real.log (Real.log a) ^ (1 / 3 : ℝ) ≤
      Real.log b ^ (2 / 3 : ℝ) * Real.log (Real.log b) ^ (1 / 3 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 < Real.log a := one_lt_log_of_ten_le ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have h2 : 0 < Real.log (Real.log a) := Real.log_pos h1
  have hllab : Real.log (Real.log a) ≤ Real.log (Real.log b) :=
    Real.log_le_log (by linarith) hlab
  apply mul_le_mul
  · exact Real.rpow_le_rpow (by linarith) hlab (by norm_num)
  · exact Real.rpow_le_rpow h2.le hllab (by norm_num)
  · exact Real.rpow_nonneg h2.le _
  · exact Real.rpow_nonneg (by linarith) _

/-- `dlt q X` unfolded. -/
lemma dlt_eq (q : ℕ) (X : ℝ) :
    dlt q X = 1 / (10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) := rfl

/-- `Re s ≥ 1 - dlt q X` implies Khale's lower bound for `σ` at `(q', t)` when `q' ≥ 3`,
`log q' ≤ log (q + 2)` and `10 ≤ |t| ≤ 3X`. -/
lemma khale_lower {q' q : ℕ} {X t σ : ℝ} (hq' : 3 ≤ q')
    (hlog : Real.log (q' : ℝ) ≤ Real.log ((q : ℝ) + 2))
    (ht10 : 10 ≤ |t|) (ht3X : |t| ≤ 3 * X) (hσ : 1 - dlt q X ≤ σ) :
    1 - 1 / (10.5 * Real.log (q' : ℝ) + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ := by
  have hq1 : (1 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 1 < q')
  have hq'pos : 0 < Real.log (q' : ℝ) := Real.log_pos hq1
  have hP := hpart_nonneg ht10
  have hM := hpart_mono ht10 ht3X
  have e1 : 61.5 * Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ) =
      61.5 * (Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) :=
    mul_assoc _ _ _
  have e2 : 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) =
      61.5 * (Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) :=
    mul_assoc _ _ _
  have hKpos : 0 < 10.5 * Real.log (q' : ℝ) + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ) := by
    rw [e1, c105, c615]
    nlinarith
  have hle : 10.5 * Real.log (q' : ℝ) + 61.5 * Real.log |t| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |t|) ^ (1 / 3 : ℝ) ≤
      10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := by
    rw [e1, e2, c105, c615]
    nlinarith
  have hdiv := one_div_le_one_div_of_le hKpos hle
  rw [dlt_eq] at hσ
  linarith

/-- `dlt q X < 1` when `q ≥ 1` and `3X ≥ 10`. -/
lemma dlt_lt_one {q : ℕ} {X : ℝ} (hq : 1 ≤ q) (hX : 10 ≤ 3 * X) : dlt q X < 1 := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hl3 : 1 < Real.log ((q : ℝ) + 2) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hq3)
  have hP := hpart_nonneg hX
  have e2 : 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) =
      61.5 * (Real.log (3 * X) ^ (2 / 3 : ℝ) * Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ)) :=
    mul_assoc _ _ _
  have hD : 1 < 10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
      Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ) := by
    rw [e2, c105, c615]
    nlinarith
  rw [dlt_eq, div_lt_one (by linarith)]
  exact hD

/-- The only Dirichlet character mod 2 is the trivial one. -/
lemma char_mod_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  apply MulChar.ext
  intro u
  have hu : (u : ZMod 2) = 1 := by
    have h0 : (u : ZMod 2) ≠ 0 := Units.ne_zero u
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact key _ h0
  rw [hu, map_one, map_one]

/-- `1 - 2^{-s} ≠ 0` for `Re s > 0`. -/
lemma euler_two_ne_zero {s : ℂ} (hs : 0 < s.re) : 1 - ((2 : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ℂ) ^ (-s) = 1 := by linear_combination -h0
  have hn : ‖((2 : ℕ) : ℂ) ^ (-s)‖ = ((2 : ℕ) : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos (by norm_num) (-s)
  rw [h1, norm_one, Complex.neg_re] at hn
  have hlt : ((2 : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

/-- **ZeroFreeKF** (n75). -/
theorem main : ArcsMSInvL.ZeroFreeKF := by
  intro hK X q _ χ s hσ ht10 ht3X
  have hs : (s.re : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
  have hs1 : s ≠ 1 := by
    intro h
    have him : s.im = 0 := by rw [h]; simp
    rw [him, abs_zero] at ht10
    norm_num at ht10
  have h3X : 10 ≤ 3 * X := le_trans ht10 ht3X
  rcases Nat.lt_or_ge q 3 with hq | hq
  · -- `q ∈ {1, 2}`: `ζ(s) ≠ 0` from the principal character mod 3.
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hlog3 : Real.log ((3 : ℕ) : ℝ) ≤ Real.log ((q : ℝ) + 2) := by
      apply Real.log_le_log (by norm_num)
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      push_cast
      linarith
    have h3 := hK 3 (1 : DirichletCharacter ℂ 3) le_rfl s.re s.im ht10
      (khale_lower le_rfl hlog3 ht10 ht3X hσ)
    rw [hs] at h3
    have hz : riemannZeta s ≠ 0 := by
      have e := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 3) hs1
      have h3' : DirichletCharacter.LFunctionTrivChar 3 s ≠ 0 := h3
      rw [e] at h3'
      exact right_ne_zero_of_mul h3'
    have hσpos : 0 < s.re := by
      have := dlt_lt_one hq1 h3X
      linarith
    obtain rfl | rfl : q = 1 ∨ q = 2 := by omega
    · rw [DirichletCharacter.LFunction_modOne_eq]
      exact hz
    · rw [char_mod_two_eq_one χ]
      have e := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) hs1
      change DirichletCharacter.LFunctionTrivChar 2 s ≠ 0
      rw [e, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
      exact mul_ne_zero (euler_two_ne_zero hσpos) hz
  · -- `q ≥ 3`: `KhaleZF` at `(q, χ)`.
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlog : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 2) :=
      Real.log_le_log hqpos (by linarith)
    rw [← hs]
    exact hK q χ hq s.re s.im ht10 (khale_lower hq hlog ht10 ht3X hσ)

end ZeroFreeKF740
