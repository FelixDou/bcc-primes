import EulerProducts1105

namespace EulerMain1105

open Finset Cof2Plan EulerFinite1105 EulerProducts1105

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem eulerEP : Cof2VrB.EulerEP := by
  classical
  intro fa ν hfa hν t w r N hw hMw hwt hr hrw hN
  dsimp only
  let M : ℕ := M0 fa ν
  let S : ℝ → ℝ := fun s => ∑ e ∈ (primorial ⌊s⌋₊).divisors.filter
    (fun e : ℕ => Nat.Coprime e M ∧ r ∣ e ∧ Nat.Coprime e N), mu e / (e.totient : ℝ)
  let b : ℝ := (r.divisors.card : ℝ) / (r.totient : ℝ)
  let g : ℝ := ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))
  let CM : ℝ := ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
  change |S t| ≤ b ∧ Rough.cZ t * |S t| ≤ CM * b * g ∧
    |Rough.cZ t * S t - Rough.cZ w * S w| ≤ CM * b * g *
      (8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ))
  have hr0 : r ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hν0 : ν.natAbs ≠ 0 := by simpa using hν
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by omega : fa ≠ 0)) hν0
  have hMeven : 2 ∣ M := ⟨fa * ν.natAbs, by dsimp [M, M0]; ring⟩
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hCMg0 : 0 ≤ CM * g := by
    have h := (normalized_product_bound ∅ (by simp) M N hM0 hN0).2
    simp only [prod_empty] at h
    exact le_trans zero_le_one h
  have hA0 : 0 ≤ CM * b * g := by nlinarith [mul_nonneg hb0 hCMg0]
  have htail0 : 0 ≤ 8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
    have hwpos : 0 < w := by linarith
    positivity
  have hfirst : |S t| ≤ b := by
    apply le_trans (first_bound t M N r hMeven hr)
    apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hcard : 1 ≤ r.divisors.card := by
      have := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hr0⟩
      omega
    exact_mod_cast hcard
  refine ⟨hfirst, ?_⟩
  by_cases hrPw : r ∣ primorial ⌊w⌋₊
  · have hrPt : r ∣ primorial ⌊t⌋₊ := hrPw.trans (primorial_dvd_primorial (Nat.floor_mono hwt))
    have hrsf : Squarefree r := (squarefree_primorial ⌊w⌋₊).squarefree_of_dvd hrPw
    let I : Finset ℕ := (primorial ⌊w⌋₊ / r).primeFactors
    let J : Finset ℕ := (primorial ⌊t⌋₊ / r).primeFactors
    let B : Finset ℕ := J \ I
    let F : ℕ → ℝ := fun p => if p ∣ M ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1)
      else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2
    let C : ℝ := (if Nat.Coprime r M ∧ Nat.Coprime r N then mu r / (r.totient : ℝ) else 0) *
      (∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1))
    have hC : |C| ≤ b := conductor_bound M N r hrsf
    have hIprime : ∀ p ∈ I, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hJprime : ∀ p ∈ J, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hIJ : I ⊆ J := by
      intro p hp
      have hp' := (quotient_primeFactors w r p hr0 hrPw).mp hp
      exact (quotient_primeFactors t r p hr0 hrPt).mpr
        ⟨hp'.1, hp'.2.1.trans (Nat.floor_mono hwt), hp'.2.2⟩
    have hB : ∀ p ∈ B, Nat.Prime p ∧ w < (p : ℝ) ∧ p ≤ ⌊t⌋₊ ∧ ¬ p ∣ M := by
      intro p hp
      rcases mem_sdiff.mp hp with ⟨hpJ, hpI⟩
      have hp' := (quotient_primeFactors t r p hr0 hrPt).mp hpJ
      have hwp : ⌊w⌋₊ < p := by
        by_contra h
        exact hpI ((quotient_primeFactors w r p hr0 hrPw).mpr ⟨hp'.1, by omega, hp'.2.2⟩)
      have hwpR : w < (p : ℝ) := Nat.lt_of_floor_lt hwp
      refine ⟨hp'.1, hwpR, hp'.2.1, ?_⟩
      intro hpM
      have hpM' : p ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hpM
      have hpMR : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpM'
      linarith
    have hnw : Rough.cZ w * S w = C * ∏ p ∈ I, F p := normalized_identity w M N r hr0 hrPw
    have hnt : Rough.cZ t * S t = C * ∏ p ∈ J, F p := normalized_identity t M N r hr0 hrPt
    have hbound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : |C * ∏ p ∈ s, F p| ≤ CM * b * g := by
      have hp := normalized_product_bound s hs M N hM0 hN0
      rw [abs_mul, abs_of_nonneg hp.1]
      calc
        _ ≤ b * (CM * g) := mul_le_mul hC hp.2 hp.1 hb0
        _ = _ := by ring
    have hcz : 0 ≤ Rough.cZ t := by
      unfold Rough.cZ
      apply prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsecond : Rough.cZ t * |S t| ≤ CM * b * g := by
      have hh := hbound J hJprime
      rw [← hnt, abs_mul, abs_of_nonneg hcz] at hh
      exact hh
    refine ⟨hsecond, ?_⟩
    have hpartial : ∀ s ⊆ B, |(C * ∏ p ∈ I, F p) * ∏ p ∈ s, F p| ≤ CM * b * g := by
      intro s hs
      have hdisj : Disjoint I s := by
        apply disjoint_left.mpr
        intro p hpI hps
        exact (mem_sdiff.mp (hs hps)).2 hpI
      rw [mul_assoc, ← prod_union hdisj]
      apply hbound
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact hIprime p hp
      · exact hJprime p (mem_sdiff.mp (hs hp)).1
    have hvary := product_variation B F (C * ∏ p ∈ I, F p) (CM * b * g) hA0 hpartial
    have hsum : (∑ p ∈ B, |F p - 1|) ≤ 8 / w +
        2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
      have hsquare := reciprocal_square_tail w (by linarith) ⌊t⌋₊ B
        (fun p hp => ⟨(hB p hp).2.1, (hB p hp).2.2.1⟩)
      have hNT : (∑ p ∈ B.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)) ≤
          ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases mem_filter.mp hp with ⟨hpB, hpN⟩
          exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hB p hpB).1, hpN, hN0⟩, (hB p hpB).2.1⟩
        · intro p hp hnot
          positivity
      calc
        _ ≤ ∑ p ∈ B, (4 * (1 / (p : ℝ) ^ 2) + 2 * (if p ∣ N then 1 / (p : ℝ) else 0)) := by
          apply sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hB p hp).1.two_le
          have hpM := (hB p hp).2.2.2
          by_cases hpN : p ∣ N
          · simp only [F, hpM, hpN, false_or, if_true]
            have h := local_increment (p : ℝ) hp2
            have hsq : (0 : ℝ) ≤ 4 * (1 / (p : ℝ) ^ 2) := by positivity
            calc
              _ ≤ 2 / (p : ℝ) := h
              _ = 2 * (1 / (p : ℝ)) := by ring
              _ ≤ _ := le_add_of_nonneg_left hsq
          · simp only [F, hpM, hpN, or_self, if_false]
            simpa only [mul_one_div, mul_zero, add_zero] using local_decrement (p : ℝ) hp2
        _ = 4 * (∑ p ∈ B, (1 : ℝ) / (p : ℝ) ^ 2) +
            2 * (∑ p ∈ B.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ)) := by
          simp only [sum_add_distrib, mul_sum, sum_filter]
        _ ≤ 8 / w + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
          calc
            _ ≤ 4 * (2 / w) + 2 * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hsquare (by norm_num))
                (mul_le_mul_of_nonneg_left hNT (by norm_num))
            _ = _ := by ring
    calc
      _ = |(C * ∏ p ∈ I, F p) * ∏ p ∈ B, F p - (C * ∏ p ∈ I, F p)| := by
        rw [hnt, hnw, ← prod_sdiff hIJ]
        congr 1
        ring
      _ ≤ (CM * b * g) * ∑ p ∈ B, |F p - 1| := hvary
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hA0
  · have hrPt : ¬ r ∣ primorial ⌊t⌋₊ := by
      intro hrPt
      have hrsf := (squarefree_primorial ⌊t⌋₊).squarefree_of_dvd hrPt
      have hrfloor : r ≤ ⌊w⌋₊ := (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ w)).mpr hrw
      exact hrPw (hrsf.dvd_primorial.trans (primorial_dvd_primorial hrfloor))
    have hz (s : ℝ) (hs : ¬ r ∣ primorial ⌊s⌋₊) : S s = 0 := by
      apply sum_eq_zero
      intro e he
      have he' := mem_filter.mp he
      exact False.elim (hs (he'.2.2.1.trans (Nat.dvd_of_mem_divisors he'.1)))
    rw [hz t hrPt, hz w hrPw]
    simp only [abs_zero, mul_zero, sub_self]
    exact ⟨hA0, mul_nonneg hA0 htail0⟩


end EulerMain1105
