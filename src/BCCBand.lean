import R2
import Opus1387Mertens
import Opus1387OneMod
import Chi4Lam1386
import Chi4Log1386
import Chi4Recip1386

/-!
# Harmonic mass in the bands of primes 3 mod 4

Use the two elementary Mangoldt estimates in S. D. Hughes's library,
and the summable nonprime tail from Mathlib. The window argument below
does not require a prime number theorem for progressions.
-/

namespace BCC.Band
open Finset Filter ArithmeticFunction

noncomputable def wt (n : ℕ) : ℝ :=
  vonMangoldt n / (n:ℝ) - ((ZMod.χ₄ n : ℤ) : ℝ) * vonMangoldt n / (n:ℝ)

noncomputable def rem (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / (n:ℝ)

noncomputable def eligible (n : ℕ) : ℝ :=
  if n.Prime then (if n % 4 = 3 then (1:ℝ)/n else 0) else 0

lemma wt_upper {n : ℕ} (hn : 2 < n) {t : ℝ} (hu : (n:ℝ) ≤ Real.exp (2*t)) :
    wt n ≤ 4*t * eligible n + 2 * rem n := by
  unfold wt eligible rem
  by_cases hp : n.Prime
  · have hn2 : n % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
    rw [ite_eq_left hp, ite_eq_left hp, vonMangoldt_apply_prime hp]
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, ite_eq_right (by omega : ¬n%4 = 3)]
      simp
    · rw [ZMod.χ₄_nat_three_mod_four h, ite_eq_left h]
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hl := (Real.log_le_iff_le_exp hn0).mpr hu
      push_cast
      field_simp
      linarith
  · rw [ite_eq_right hp, ite_eq_right hp, mul_zero, zero_add, mul_div_assoc]
    have ha := (Opus1387F.chi_bounds n).1
    have hb : 0 ≤ vonMangoldt n / (n:ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    nlinarith

lemma wt_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |(∑ n ∈ Icc 1 ⌊Real.exp t⌋₊, wt n) - t| ≤ C := by
  obtain ⟨C, hC, hc⟩ := Opus1387M.mertensLam
  obtain ⟨D, hD, hd⟩ := Chi4Lam1386.main Chi4Recip1386.main Chi4Log1386.main
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro t ht
  have h := hc (Real.exp t) (Real.one_le_exp_iff.mpr ht)
  rw [Real.log_exp] at h
  simp only [wt, sum_sub_distrib]
  rw [sub_right_comm]
  exact (abs_sub _ _).trans (add_le_add h (hd _))

theorem h3 : OMA.R_arxiv_2401_00270_R2.H3 := by
  obtain ⟨C, hC, hc⟩ := wt_bound
  obtain ⟨E, hE, he⟩ := Opus1387F.tail_bound
  refine ⟨1/8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*(C+E))] with t ht hbig
  let U := Icc 1 ⌊Real.exp (2*t)⌋₊
  let V := Icc 1 ⌊Real.exp t⌋₊
  let s := U \ V
  have hsub : V ⊆ U := Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
  have hlo := abs_le.mp (hc (2*t) (by linarith))
  have hhi := abs_le.mp (hc t (by linarith))
  have hmain : t - 2*C ≤ ∑ n ∈ s, wt n := by
    dsimp only [s]
    rw [sum_sdiff_eq_sub hsub]
    dsimp only [U,V]
    linarith only [hlo.1, hhi.2]
  have hs (n : ℕ) (hn : n ∈ s) : 2 < n ∧ (n:ℝ) ≤ Real.exp (2*t) := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hn
    obtain ⟨h3,h4⟩ := mem_Icc.mp h1
    have h5 : ⌊Real.exp t⌋₊ < n := lt_of_not_ge fun h => h2 (mem_Icc.mpr ⟨h3,h⟩)
    have h6 : 2 ≤ ⌊Real.exp t⌋₊ := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp t])
    exact ⟨h6.trans_lt h5, (Nat.le_floor_iff (Real.exp_pos _).le).mp h4⟩
  have hmajor := hmain.trans (sum_le_sum fun n hn => wt_upper (hs n hn).1 (hs n hn).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hmajor
  have hrem : ∑ n ∈ s, rem n ≤ E := he s
  have heq : s.filter Nat.Prime =
      (range (⌊Real.exp (2*t)⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ Real.exp t < (q:ℝ)) := by
    apply Finset.ext
    intro q
    rw [mem_filter, mem_filter, mem_range, ← Nat.floor_lt (Real.exp_pos t).le]
    dsimp only [s, U, V]
    rw [Finset.mem_sdiff, mem_Icc, mem_Icc]
    constructor
    · rintro ⟨⟨⟨_,_⟩,_⟩,hp⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨_,hp,_⟩
      have hq := hp.pos
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩,hp⟩
  rw [← heq, sum_filter]
  change 1 / 8 ≤ ∑ n ∈ s, eligible n
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 4*t)
  linarith only [hbig,hmajor,hrem]

end BCC.Band

