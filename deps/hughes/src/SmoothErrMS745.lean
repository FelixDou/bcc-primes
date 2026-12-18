import MsChain

/-!
# Mellin, unit: C1 `SmoothErrMC` (node n52), the paper line 863

For every `q : ℕ` (including `q = 0`), every `χ : DirichletCharacter ℂ q`, real `t`, `h > 0`, `y > 0`:
`‖pre χ t y - smo χ t h y‖ ≤ h y + 1`, with `pre`, `smo`, `mc`, `wt` the frozen `ArcsMSCore` objects.
Adapted from ZetaSum `SmoothErr702` (another stage; there the coefficient was `n^{iu}`), under a fresh
namespace with fresh declaration names. The new input is `‖mc χ t n‖ ≤ 1` for `n ≥ 1`:
`|μ(n)| ≤ 1`, `‖χ n‖ ≤ 1` (`DirichletCharacter.norm_le_one`, every modulus), `‖n^{-it}‖ = n^0 = 1`.
* for `1 ≤ n ≤ ⌊y⌋`, `0 < n/y ≤ 1`, so `w_h(n/y) = 1` and those terms of `smo` are those of `pre`;
* the rest of `smo` runs over `n ∈ (⌊y⌋, ⌊(1+h)y⌋]`, each term of norm `≤ 1` (`0 ≤ w_h ≤ 1`);
* there are `⌊(1+h)y⌋ - ⌊y⌋ < (1+h)y - (y - 1) = h y + 1` of them.
-/

namespace ArcsMSC1SE745

open Complex ArcsMSCore

/-- `w_h(x) = 1` for `0 < x ≤ 1`. -/
lemma wt_eq_one {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (hx1 : x ≤ 1) : wt h x = 1 := by
  rw [wt, ite_eq_left hx, max_eq_left (by linarith : 0 ≤ 1 + h - x),
    max_eq_left (by linarith : 0 ≤ 1 - x)]
  have hdiff : 1 + h - x - (1 - x) = h := by ring
  rw [hdiff, div_self hh.ne']

/-- `0 ≤ w_h(x) ≤ 1` for every real `x`. -/
lemma wt_mem_unit {h : ℝ} (hh : 0 < h) (x : ℝ) : 0 ≤ wt h x ∧ wt h x ≤ 1 := by
  by_cases hx : 0 < x
  · by_cases hx1 : x ≤ 1
    · rw [wt_eq_one hh hx hx1]
      exact ⟨by norm_num, le_rfl⟩
    · rw [wt, ite_eq_left hx, max_eq_right (by linarith : 1 - x ≤ 0), sub_zero]
      exact ⟨div_nonneg (le_max_right _ _) hh.le,
        (div_le_one hh).2 (max_le (by linarith) hh.le)⟩
  · simp [wt, hx]

/-- `‖μ(n) χ(n) n^{-it}‖ ≤ 1` for `n ≥ 1`, every modulus `q`. -/
lemma mc_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖mc χ t n‖ ≤ 1 := by
  have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hchi : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  have hph : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    simp
  rw [mc, norm_mul, norm_mul, hph, mul_one]
  calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ n‖ ≤ 1 * 1 :=
        mul_le_mul hmu hchi (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `⌊y⌋ ≤ ⌊(1+h) y⌋` for `h, y ≥ 0`. -/
lemma floor_le_floor {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) : ⌊y⌋₊ ≤ ⌊(1 + h) * y⌋₊ :=
  Nat.floor_mono (by nlinarith)

/-- The number of tail indices is `< h y + 1`. -/
lemma tail_card_lt {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) < h * y + 1 := by
  rw [Nat.cast_sub (floor_le_floor hh hy)]
  have hup := Nat.floor_le (by positivity : 0 ≤ (1 + h) * y)
  have hlow := Nat.lt_floor_add_one y
  nlinarith

/-- `smo = pre + (tail over (⌊y⌋, ⌊(1+h)y⌋])`. -/
lemma smo_split {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    smo χ t h y = pre χ t y +
      ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ) := by
  have hfl := floor_le_floor hh.le hy.le
  have hU : Finset.Icc 1 ⌊(1 + h) * y⌋₊ =
      Finset.Icc 1 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hD : Disjoint (Finset.Icc 1 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn hm
    omega
  unfold smo
  rw [hU, Finset.sum_union hD]
  congr 1
  unfold pre
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hny' : (n : ℝ) ≤ y := (Nat.cast_le.mpr hny).trans (Nat.floor_le hy.le)
  rw [wt_eq_one hh (div_pos hn0 hy) ((div_le_one hy).2 hny')]
  simp

/-- The bound by the exact number of tail indices. -/
theorem smoothErr_card {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {h y : ℝ} (hh : 0 < h)
    (hy : 0 < y) :
    ‖pre χ t y - smo χ t h y‖ ≤ ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by
  rw [smo_split χ t hh hy, sub_add_cancel_left, norm_neg]
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, ‖mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + h) * y⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      have hw := wt_mem_unit hh ((n : ℝ) / y)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1]
      calc ‖mc χ t n‖ * wt h ((n : ℝ) / y) ≤ 1 * 1 :=
            mul_le_mul (mc_norm_le χ t hn0) hw.2 hw.1 zero_le_one
        _ = 1 := one_mul 1
    _ = ((⌊(1 + h) * y⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) := by simp

/-- **C1** `SmoothErrMC` (n52). -/
theorem smoothErrMC : ArcsMSChain.SmoothErrMC := by
  intro q χ t h y hh hy
  exact ((smoothErr_card χ t hh hy).trans_lt (tail_card_lt hh.le hy.le)).le

end ArcsMSC1SE745
