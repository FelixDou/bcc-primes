import Mathlib

/-!
# Primes in dyadic intervals: a Chebyshev-type lower bound (Erdős's argument for Bertrand's postulate, made quantitative)
-/

namespace DyadicPrimesJob

/-- The number of primes `p` with `y < p ≤ 2y`, for real `y`. -/
noncomputable def dyadicCount (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊2 * y⌋₊).filter fun p : ℕ => p.Prime ∧ y < (p : ℝ)).card

open scoped BigOperators

lemma centralBinom_le_with_count (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let Q := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  have hdisj : Disjoint S Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    simp only [Finset.mem_range] at hp'
    simp only [Finset.mem_Ioc] at hq'
    omega
  have hfactor : n.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ Q, f p := by
    rw [← Finset.prod_union hdisj]
    have hsub : S ∪ Q ⊆ Finset.range (2 * n + 1) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        apply Finset.mem_range.mpr
        omega
      · exact Finset.mem_range.mpr (by
          have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          omega)
    have heq : (∏ p ∈ S ∪ Q, f p) = ∏ p ∈ Finset.range (2 * n + 1), f p := by
      apply Finset.prod_subset hsub
      intro p hp hnot
      dsimp only [f]
      by_cases hpp : p.Prime
      · have hsmall : 2 * n / 3 < p := by
          by_contra! h
          apply hnot
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hpp⟩)
        have hpn : p ≤ n := by
          by_contra! h
          apply hnot
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨h, by have := Finset.mem_range.mp hp; omega⟩, hpp⟩)
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn
          (by omega), pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpp, pow_zero]
    rw [heq]
    exact n.prod_pow_factorization_centralBinom.symm
  have hsmall : (∏ p ∈ S, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_lt.le, hle⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hp, hgt⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp hp).2.one_lt.le ?_).trans
          (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hgt))
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
  rw [hfactor]
  apply mul_le_mul' hsmall
  calc
    (∏ p ∈ Q, f p) ≤ ∏ p ∈ Q, 2 * n :=
      Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ Q.card := Finset.prod_const _

lemma eventually_log_error : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    4 ≤ n ∧ Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (n : ℝ) * Real.log 4 / 6 := by
  have hfour : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show 0 < Real.log 4 / 24 by positivity)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hlog
  refine ⟨max 4 ⌈x0⌉₊, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htwo : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have htwo1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    linarith
  have hx0le : x0 ≤ 2 * (n : ℝ) := by
    have hceil : (⌈x0⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (le_max_right 4 ⌈x0⌉₊).trans hn
    exact (Nat.le_ceil x0).trans (hceil.trans (by linarith))
  have hlognonneg := Real.log_nonneg htwo1
  have hlogbound : Real.log (2 * (n : ℝ)) ≤
      (Real.log 4 / 24) * Real.sqrt (2 * (n : ℝ)) := by
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg hlognonneg, abs_of_nonneg (Real.sqrt_nonneg _)] using
      hx0 (2 * (n : ℝ)) hx0le
  have hs : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hs1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) :=
    (Real.le_sqrt (by norm_num) htwo.le).mpr (by simpa using htwo1)
  have hlogn : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log hnpos (by linarith)
  refine ⟨hn4, ?_⟩
  calc
    Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ))
        ≤ Real.log (2 * (n : ℝ)) +
            Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) :=
      add_le_add hlogn (mul_le_mul_of_nonneg_right hs hlognonneg)
    _ ≤ 2 * Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hs1 hlognonneg]
    _ ≤ 2 * Real.sqrt (2 * (n : ℝ)) *
          ((Real.log 4 / 24) * Real.sqrt (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hlogbound (by positivity)
    _ = (Real.log 4 / 12) * Real.sqrt (2 * (n : ℝ)) ^ 2 := by ring
    _ = (n : ℝ) * Real.log 4 / 6 := by
      rw [Real.sq_sqrt htwo.le]
      ring

/-- Natural form: at least `c n / log n` primes in `(n, 2n]`. -/
theorem dyadic_nat : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    c * (n : ℝ) / Real.log (n : ℝ) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  have hfour : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨n0, hn0⟩ := eventually_log_error
  refine ⟨Real.log 4 / 12, by positivity, n0, ?_⟩
  intro n hn
  obtain ⟨hn4, herror⟩ := hn0 n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let q := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card
  have hprodNat : 4 ^ n ≤ n *
      ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ q) :=
    (Nat.four_pow_lt_mul_centralBinom n hn4).le.trans
      (Nat.mul_le_mul_left n (centralBinom_le_with_count n (by omega)))
  have hprod : (4 : ℝ) ^ n ≤ (n : ℝ) *
      ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * (n : ℝ)) ^ q) := by
    exact_mod_cast hprodNat
  have hlogs := Real.log_le_log (by positivity : (0 : ℝ) < 4 ^ n) hprod
  rw [Real.log_mul hnpos.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlogs
  simp only [Real.log_pow] at hlogs
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hthird := mul_le_mul_of_nonneg_right hdiv hfour.le
  have hq : (n : ℝ) * Real.log 4 / 6 ≤ (q : ℝ) * Real.log (2 * (n : ℝ)) := by
    linarith only [hlogs, herror, hthird]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
    linarith only [h]
  have hbig := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  apply (div_le_iff₀ hlogn).mpr
  linarith only [hq, hbig]

/-- Real form: at least `c y / log y` primes in `(y, 2y]`. -/
theorem dyadic_real : ∃ c : ℝ, 0 < c ∧ ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y →
    c * y / Real.log y ≤ (dyadicCount y : ℝ) := by
  obtain ⟨c, hc, n0, hn0⟩ := dyadic_nat
  refine ⟨c / 2, by positivity, (n0 : ℝ) + 4, ?_⟩
  intro y hy
  have hy4 : (4 : ℝ) ≤ y := by linarith only [hy, (Nat.cast_nonneg n0 : (0 : ℝ) ≤ n0)]
  have hyn0 : (n0 : ℝ) ≤ y := by linarith only [hy]
  let n := ⌊y⌋₊
  have hn0le : n0 ≤ n := Nat.le_floor hyn0
  have hn2 : 2 ≤ n := Nat.le_floor (show (2 : ℝ) ≤ y by linarith only [hy4])
  have hn2real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith only [hn2real]
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith only [hy4])
  have hnext : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hy2n : y ≤ 2 * (n : ℝ) := by linarith only [hnext, hn2real]
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hn2real])
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith only [hy4])
  have hlogs : Real.log (n : ℝ) ≤ Real.log y := Real.log_le_log hnpos hny
  have hcount : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ dyadicCount y := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hnp, hpn⟩ := Finset.mem_Ioc.mp hpI
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hprime.one_lt.le, ?_⟩, hprime, ?_⟩
    · apply Nat.le_floor
      have hpnreal : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpn
      linarith only [hpnreal, hny]
    · have hsucc : n + 1 ≤ p := by omega
      have hsuccreal : (n : ℝ) + 1 ≤ p := by exact_mod_cast hsucc
      exact hnext.trans_le hsuccreal
  have hnatural := (div_le_iff₀ hlogn).mp (hn0 n hn0le)
  have hcountreal :
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) ≤ (dyadicCount y : ℝ) := by
    exact_mod_cast hcount
  have hbound : c * (n : ℝ) ≤ (dyadicCount y : ℝ) * Real.log (n : ℝ) :=
    hnatural.trans (mul_le_mul_of_nonneg_right hcountreal hlogn.le)
  apply (div_le_iff₀ hlogy).mpr
  calc
    c / 2 * y ≤ c * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hy2n hc.le
      linarith only [h]
    _ ≤ (dyadicCount y : ℝ) * Real.log (n : ℝ) := hbound
    _ ≤ (dyadicCount y : ℝ) * Real.log y :=
      mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg _)

/-- Pin: the definition counts what it should. -/
theorem dyadicCount_pin : dyadicCount 5 = 1 ∧ dyadicCount (11 / 2) = 2 ∧ dyadicCount 1 = 1 := by
  have h10 : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  have h11 : Finset.Icc (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  have h2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hf11 : ⌊2 * (11 / 2 : ℝ)⌋₊ = 11 := by
    rw [show (2 : ℝ) * (11 / 2) = 11 by norm_num]
    norm_num
  constructor
  · norm_num [dyadicCount, h10, Finset.filter_insert, Finset.filter_singleton]
  constructor
  · unfold dyadicCount
    rw [hf11, h11]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  · norm_num [dyadicCount, h2, Finset.filter_insert, Finset.filter_singleton]

end DyadicPrimesJob
