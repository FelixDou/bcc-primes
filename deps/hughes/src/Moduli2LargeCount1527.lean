import Moduli2Plan
import Moduli2Aux1517

/-!
# Proof of `Moduli2Plan.LargeCount` (intermediate (iv), the second half of route step (7))

`PrimePairsBody → LargeCountBody`. Given `κ > 0`, `PrimePairsBody` gives `N`, `m > 0` and `x3` with
`m x / (log x)^2 ≤ #pairSet N κ x` for `x ≥ x3`. For `x` large the map `(a, h) ↦ a h - 2` sends `pairSet N κ x`
injectively into the primes `p ∈ (x, 2x]` with `LargeFactor κ p`:

* the image: `p = a h - 2` is prime with `x < p ≤ 2x` (in `pairSet` by definition), so `1 ≤ p ≤ ⌊2x⌋`; and `q := h`
 is a prime factor of `p + 2 = a h` with `h ≥ p exp(-(log p)^κ)`, because `a ≤ exp(2σ)`, `σ = ∑ w_i`, and
 `2σ ≤ (log x)^κ ≤ (log p)^κ` (`Moduli2Aux1517.largeFactor_shifted`);
* injectivity: the bands are pairwise disjoint (`2 w_i ≤ w_j` for `i < j`), and `h` exceeds every band prime, because
 every band prime is `≤ exp(2σ)` and `exp(2σ) · exp(2σ) ≤ x < a h ≤ exp(2σ) h` once `4σ ≤ log x`
 (`Moduli2Aux1517.band_shifted_pair_injOn`).

"x large" is: `1 ≤ x`, `1 ≤ log x`, `2σ ≤ (log x)^κ`, `4σ ≤ log x`; `σ = (log x)^(k κ) ∑_{i ≤ N} 16^i` with
`k κ < κ` and `k κ < 1`, so these hold eventually.

Imports the frozen `Moduli2Plan` (closure: `Moduli2Defs`, `ModuliPlan`, `ModuliDefs`, `FundLemmaDefs`) and the
plan-free helper `Moduli2Aux1517` (unchanged). No pack file is used: the three small facts taken from the pack's
`ModuliAuxScale` (band bounds, band separation, a growth comparison) are re-proved here under fresh names.
-/

namespace Moduli2LargeCount1527

open Finset Filter ModuliPlan Moduli2Plan

lemma k_lt_self' {κ : ℝ} (hκ : 0 < κ) : k κ < κ :=
  lt_of_le_of_lt (min_le_left _ _) (by linarith)

lemma k_lt_one' (κ : ℝ) : k κ < 1 :=
  lt_of_le_of_lt (min_le_right _ _) (by norm_num)

/-- `C t^a ≤ t^b` for `t` large, when `a < b` (any real `C`). -/
lemma eventually_mul_rpow_le' {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * t ^ a ≤ t ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C), eventually_gt_atTop (0 : ℝ)] with t hC ht
  calc
    C * t ^ a ≤ t ^ (b - a) * t ^ a := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _)
    _ = t ^ b := by rw [← Real.rpow_add ht]; congr 1; ring

/-- The two ends of a band: `exp w0 < p ≤ exp (c w0)`. -/
lemma band_bounds' {c w0 : ℝ} {p : ℕ} (hp : p ∈ Moduli.band c w0) :
    Real.exp w0 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w0) := by
  obtain ⟨hpR, -, hpL⟩ := Finset.mem_filter.mp hp
  refine ⟨hpL, ?_⟩
  have hpF : p ≤ ⌊Real.exp (c * w0)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
  exact le_trans (by exact_mod_cast hpF) (Nat.floor_le (Real.exp_pos _).le)

lemma w_nonneg' (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) (i : Fin (N+1)) : 0 ≤ w N κ x i := by
  unfold w
  exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) _) (by positivity)

lemma w_separated' (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) {i j : Fin (N+1)} (hij : i < j) :
    2 * w N κ x i ≤ w N κ x j := by
  have hpow : (16 : ℝ) ^ (i.val + 1) ≤ 16 ^ j.val := pow_le_pow_right₀ (by norm_num) hij
  rw [pow_succ] at hpow
  have hpow0 : 0 ≤ (16 : ℝ) ^ i.val := by positivity
  have hL := Real.rpow_nonneg (Real.log_nonneg hx) (k κ)
  have h2 : 2 * (16 : ℝ) ^ i.val ≤ 16 ^ j.val := by linarith
  have hm := mul_le_mul_of_nonneg_left h2 hL
  dsimp [w]
  nlinarith

lemma bands_disjoint' (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∀ i j : Fin (N+1), i ≠ j →
      Disjoint (Moduli.band 2 (w N κ x i)) (Moduli.band 2 (w N κ x j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨hli, hui⟩ := band_bounds' hpi
  obtain ⟨hlj, huj⟩ := band_bounds' hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := Real.exp_le_exp.mpr (w_separated' N κ hx hlt)
    linarith
  · have h := Real.exp_le_exp.mpr (w_separated' N κ hx hgt)
    linarith

/-- A tuple product is at most `exp (2 ∑ w_i)`. -/
lemma tupleProd_le_exp {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) :
    (tupleProd a : ℝ) ≤ Real.exp (2 * ∑ i, w N κ x i) := by
  unfold tupleProd
  rw [Nat.cast_prod, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    exact (band_bounds' (a i).2).2

/-- "x large": `1 ≤ x`, `1 ≤ log x`, `2 σ ≤ (log x)^κ`, `4 σ ≤ log x`, `σ = ∑ w_i`. -/
lemma eventually_scale (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      2 * ∑ i, w N κ x i ≤ Real.log x ^ κ ∧ 4 * ∑ i, w N κ x i ≤ Real.log x := by
  have hsum : ∀ x : ℝ, ∑ i, w N κ x i = Real.log x ^ k κ * ∑ i : Fin (N+1), (16 : ℝ) ^ i.val := by
    intro x
    simp only [w, ← Finset.mul_sum]
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually
      (eventually_mul_rpow_le' (k_lt_self' hκ) (2 * ∑ i : Fin (N+1), (16 : ℝ) ^ i.val)),
    Real.tendsto_log_atTop.eventually
      (eventually_mul_rpow_le' (k_lt_one' κ) (4 * ∑ i : Fin (N+1), (16 : ℝ) ^ i.val))]
    with x hx1 hL1 h2 h4
  rw [Real.rpow_one] at h4
  refine ⟨hx1, hL1, ?_, ?_⟩
  · rw [hsum]
    linarith
  · rw [hsum]
    linarith

/-- What membership in `pairSet` gives, with `a h - 2` as a natural number. -/
lemma pair_facts {N : ℕ} {κ x : ℝ} {z : Tuples N κ x × ℕ} (hz : z ∈ pairSet N κ x) :
    z.2.Prime ∧ 2 < tupleProd z.1 * z.2 ∧
      x < ((tupleProd z.1 * z.2 - 2 : ℕ) : ℝ) ∧ ((tupleProd z.1 * z.2 - 2 : ℕ) : ℝ) ≤ 2 * x ∧
      (tupleProd z.1 * z.2 - 2).Prime := by
  obtain ⟨a, h⟩ := z
  simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_Icc] at hz
  obtain ⟨-, hhp, hlo, hhi, hpp⟩ := hz
  simp only [shift] at hlo hhi hpp
  rw [Moduli2Aux1517.shifted_toNat_eq] at hpp
  have hpos : 2 < tupleProd a * h := by
    have := hpp.two_le
    omega
  have hcast : ((((tupleProd a * h : ℕ) : ℤ) - 2 : ℤ) : ℝ) = ((tupleProd a * h - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpos.le, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat]
  rw [hcast] at hlo hhi
  exact ⟨hhp, hpos, hlo, hhi, hpp⟩

/-- Intermediate (iv): `Moduli2Plan.LargeCount`. -/
theorem largeCount : Moduli2Plan.LargeCount := by
  intro hPP κ hκ
  obtain ⟨N, m, x3, hm, hcount⟩ := hPP κ hκ
  obtain ⟨x5, hx5⟩ := Filter.eventually_atTop.mp (eventually_scale N hκ)
  refine ⟨m, max x3 x5, hm, ?_⟩
  intro x hx
  have hx3 : x3 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hx1, hL1, hL2, hL4⟩ := hx5 x ((le_max_right _ _).trans hx)
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := by linarith
  have hσ0 : 0 ≤ ∑ i, w N κ x i := Finset.sum_nonneg (fun i _ => w_nonneg' N κ hx1 i)
  refine le_trans (hcount x hx3) ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun z : Tuples N κ x × ℕ => (shift (tupleProd z.1) z.2).toNat)
  · -- the image: a prime of `(x, 2x]` with `LargeFactor κ`
    intro z hz
    obtain ⟨hhp, hpos, hlo, hhi, hpp⟩ := pair_facts (Finset.mem_coe.mp hz)
    have hfz : (shift (tupleProd z.1) z.2).toNat = tupleProd z.1 * z.2 - 2 :=
      Moduli2Aux1517.shifted_toNat_eq _ _
    rw [Finset.mem_coe, Finset.mem_filter]
    dsimp only
    rw [hfz]
    refine ⟨?_, hlo⟩
    simp only [Moduli2.good, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpp.one_lt.le, Nat.le_floor hhi⟩, hpp, ?_⟩
    have hlogp : Real.log x ≤ Real.log ((tupleProd z.1 * z.2 - 2 : ℕ) : ℝ) :=
      Real.log_le_log hxpos hlo.le
    exact Moduli2Aux1517.largeFactor_shifted (σ := ∑ i, w N κ x i) hhp hpos.le
      (tupleProd_le_exp z.1)
      (hL2.trans (Real.rpow_le_rpow hlogx hlogp hκ.le))
  · -- injectivity, from disjoint bands and `h` larger than every band prime
    have hinj := Moduli2Aux1517.band_shifted_pair_injOn (bands_disjoint' N κ hx1)
    refine (hinj.mono ?_).congr ?_
    · intro z hz
      obtain ⟨hhp, hpos, hlo, -, -⟩ := pair_facts (Finset.mem_coe.mp hz)
      refine ⟨hhp, ?_, hpos.le⟩
      intro i p hp
      -- `p ≤ exp (2 σ) < h`
      have hpw : (p : ℝ) ≤ Real.exp (2 * ∑ i, w N κ x i) := by
        have h1 := (band_bounds' hp).2
        have h2 : w N κ x i ≤ ∑ j, w N κ x j :=
          Finset.single_le_sum (fun j _ => w_nonneg' N κ hx1 j) (Finset.mem_univ i)
        exact h1.trans (Real.exp_le_exp.mpr (by linarith))
      have ha := tupleProd_le_exp z.1
      have hmulR : ((tupleProd z.1 * z.2 : ℕ) : ℝ) = (tupleProd z.1 : ℝ) * (z.2 : ℝ) := by
        push_cast; ring
      have hsubR : ((tupleProd z.1 * z.2 - 2 : ℕ) : ℝ) = ((tupleProd z.1 * z.2 : ℕ) : ℝ) - 2 := by
        rw [Nat.cast_sub hpos.le, Nat.cast_ofNat]
      have hxlt : x < (tupleProd z.1 : ℝ) * (z.2 : ℝ) := by
        rw [← hmulR]
        linarith
      have hle1 : (tupleProd z.1 : ℝ) * (z.2 : ℝ) ≤ Real.exp (2 * ∑ i, w N κ x i) * (z.2 : ℝ) :=
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      have hexp4 : Real.exp (2 * ∑ i, w N κ x i) * Real.exp (2 * ∑ i, w N κ x i) ≤ x := by
        rw [← Real.exp_add]
        calc Real.exp (2 * ∑ i, w N κ x i + 2 * ∑ i, w N κ x i) ≤ Real.exp (Real.log x) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = x := Real.exp_log hxpos
      have hlt : Real.exp (2 * ∑ i, w N κ x i) < (z.2 : ℝ) :=
        lt_of_mul_lt_mul_left (by linarith) (Real.exp_pos _).le
      exact_mod_cast hpw.trans_lt hlt
    · intro z _
      show (∏ i, (z.1 i).1) * z.2 - 2 = (shift (tupleProd z.1) z.2).toNat
      exact (Moduli2Aux1517.shifted_toNat_eq _ _).symm

end Moduli2LargeCount1527
