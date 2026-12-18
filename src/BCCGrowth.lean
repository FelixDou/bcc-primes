import Statements
import FarRight740
import LeanLabBV.PNTPort.StrongPNT.ZetaBounds
import LeanLabBV.PNTPort.DirichletZF.Growth

/-!
# Polynomial growth on discs in the zero-free half-plane

Use the Euler--Maclaurin formula at cutoff 1 from PrimeNumberTheoremAnd,
as carried by GoldbachLean and the Hughes release. The Dirichlet-series
bound is adapted from Hughes's FarRight740.lean (2026, Apache 2.0).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace BCC.Growth
open Complex Finset Metric LSeries
open scoped LSeries.notation

lemma zeta {s : ℂ} (hr : 1/2 ≤ s.re) (hi : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 + 2*‖s‖ := by
  have hs : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro he; norm_num [he] at hi
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at hi
  have hn : 1 ≤ ‖1-s‖ := by
    apply le_trans _ (abs_im_le_norm (1-s))
    simpa using hi
  have hA : ‖∑ n ∈ range (1+1), 1 / (n:ℂ)^s‖ ≤ 1 := by
    simp [sum_range_succ, zero_cpow hs0]
  have hB : ‖(-(↑(1:ℕ) : ℂ) ^ (1-s)) / (1-s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Nat.cast_one, one_cpow, norm_one]
    exact div_le_one_of_le₀ hn (by linarith)
  have hC : ‖(-(↑(1:ℕ) : ℂ) ^ (-s)) / 2‖ ≤ 1 := by norm_num
  have hD := ZetaBnd_aux1b 1 le_rfl (t := s.im) hs
  rw [Complex.re_add_im, Nat.cast_one, Real.one_rpow] at hD
  have hE := hD.trans (show (1:ℝ)/s.re ≤ 2 by rw [div_le_iff₀ hs]; linarith)
  rw [← Zeta0EqZeta (N := 1) (by decide) hs hs1, riemannZeta0]
  refine norm_add₄_le.trans ?_
  rw [norm_mul]
  linarith only [hA,hB,hC,mul_le_mul_of_nonneg_left hE (norm_nonneg s)]

lemma euler {q : ℕ} [NeZero q] {s : ℂ} (hs : 0 < s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p:ℂ)^(-s))‖ ≤ (q:ℝ) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p:ℝ) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
      intro p hp
      have h := (Nat.mem_primeFactors.mp hp).1
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_natCast_cpow_of_pos h.pos, neg_re]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1:ℝ) ≤ p) (neg_nonpos.mpr hs.le)]
    _ ≤ _ := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

lemma crude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hr : 1/2 ≤ s.re) (hi : χ ≠ 1 ∨ 1 ≤ |s.im|) :
    ‖χ.LFunction s‖ ≤ q * (3 + 2 * ‖s‖) := by
  by_cases he : χ = 1
  · subst χ
    have hh := hi.resolve_left (not_not.mpr rfl)
    have hne : s ≠ 1 := by intro h; norm_num [h] at hh
    change ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤ _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne, norm_mul]
    exact mul_le_mul (euler (by linarith)) (zeta hr hh) (norm_nonneg _) (by positivity)
  · have h := LeanLabBV.PNTPort.DirichletZF.norm_LFunction_le he
      (by linarith : 0 < s.re)
    refine h.trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by linarith : 0 < s.re)]
    nlinarith [norm_nonneg s]

lemma right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : ‖χ.LFunction s‖ ≤ 1 + 1/(s.re-1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsN : Summable (fun n : ℕ => ‖term ↗χ s n‖) :=
    Summable.norm (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs)
  have hsR : Summable (fun n : ℕ => 1 / (n:ℝ)^s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  have hre0 : s.re ≠ 0 := by linarith
  calc
    _ ≤ ∑' n, ‖term ↗χ s n‖ := norm_tsum_le_tsum_norm hsN
    _ ≤ ∑' n : ℕ, 1 / (n:ℝ)^s.re := by
      apply hsN.tsum_le_tsum _ hsR
      intro n
      rw [norm_term_eq]
      split_ifs with hn
      · subst n; simp [Real.zero_rpow hre0]
      · exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
    _ = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := by
      rw [hsR.tsum_eq_zero_add]
      simp [Real.zero_rpow hre0]
    _ ≤ _ := FarRight740.zeta_real_le hs

noncomputable def center (t : ℝ) : ℂ := 2 + (t : ℂ)*Complex.I

lemma center_re (t : ℝ) : (center t).re = 2 := by simp [center]
lemma center_im (t : ℝ) : (center t).im = t := by simp [center]

lemma geometry {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {t : ℝ}
    (ht : χ ≠ 1 ∨ 3 ≤ |t|) {s : ℂ} (hs : s ∈ ball (center t) (7/5)) :
    1/2 < s.re ∧ (χ ≠ 1 ∨ 1 ≤ |s.im|) ∧ ‖s‖ ≤ 4 + |t| := by
  rw [mem_ball, dist_eq_norm] at hs
  have hr := abs_lt.mp ((abs_re_le_norm _).trans_lt hs)
  have hi := abs_lt.mp ((abs_im_le_norm _).trans_lt hs)
  rw [sub_re, center_re] at hr
  rw [sub_im, center_im] at hi
  refine ⟨by linarith, ?_, ?_⟩
  · rcases ht with h | h
    · exact Or.inl h
    · right
      rcases le_or_gt 0 t with h' | h'
      · rw [abs_of_nonneg h'] at h
        exact (show 1 ≤ s.im by linarith).trans (le_abs_self _)
      · rw [abs_of_neg h'] at h
        exact (show 1 ≤ -s.im by linarith).trans (neg_le_abs _)
  · have hc : ‖center t‖ ≤ 2 + |t| := by
      unfold center
      apply (norm_add_le _ _).trans
      simp
    linarith [norm_le_norm_sub_add s (center t)]

end BCC.Growth

