import MsPlan

/-!
# unit: `ArcsMSPlan.LRight` (node n25, the paper line 859)

For `q ≥ 1`, `χ` mod `q`, `σ ≥ 1`, `|τ| ≥ 1`: `‖L(σ + iτ, χ)‖ ≤ 5 log(q(|τ| + 2))`.

Proof.
* `σ > 1`. Put `K = ⌊|τ|⌋ + 2`, `M = qK`, `S(n) = ∑_{1 ≤ k ≤ n} χ(k)`, `m = S(q)/q`. Split the
 Dirichlet series at `M`. The head is at most `∑_{n ≤ M} 1/n ≤ 1 + log M`. For the tail,
 Mathlib's Abel summation `LSeries_eq_mul_integral'` gives `s ∫_{t > 1} A(t) t^{-s-1} dt`, where
 `A(t) = 0` for `t ≤ M` and `A(t) = m(t - M) + R(t)` for `t > M`, with `R(t) = S(⌊t⌋) - m t`,
 `|R| ≤ 2q` (periodicity: `S(n + q) = S(n) + S(q)`, and `S(qK) = mqK`). The `m`-part is exactly
 `m M^{1-s}/(s-1)`, of norm `≤ 1`; the `R`-part is at most `|s| 2q M^{-σ}/σ ≤ 2(1 + |τ|)/K ≤ 2`.
 So `‖L‖ ≤ 4 + log q + log(|τ| + 2) ≤ 5 log(q(|τ| + 2))`, as `log(|τ| + 2) ≥ log 3 ≥ 1`.
* `σ = 1`. `LFunction χ` is continuous at `1 + iτ ≠ 1` (`differentiableAt_LFunction`), and equals
 the series for `σ > 1` (`LFunction_eq_LSeries`); the bound passes to the limit `σ → 1⁺`.
-/

namespace LRight730

open Complex Filter Topology Finset MeasureTheory

section chars

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Partial sums `S(n) = ∑_{1 ≤ k ≤ n} χ(k)`. -/
noncomputable def S (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ k

lemma S_zero : S χ 0 = 0 := by simp [S]

lemma S_succ (n : ℕ) : S χ (n + 1) = S χ n + χ ((n + 1 : ℕ) : ZMod q) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma S_add_q (n : ℕ) : S χ (n + q) = S χ n + S χ q := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [show n + 1 + q = (n + q) + 1 by ring, S_succ, ih, S_succ]
    have h : ((n + q + 1 : ℕ) : ZMod q) = ((n + 1 : ℕ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [h]
    ring

lemma S_add_mul (a K : ℕ) : S χ (a + q * K) = S χ a + K * S χ q := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show a + q * (K + 1) = (a + q * K) + q by ring, S_add_q, ih]
    push_cast
    ring

lemma norm_S_le (n : ℕ) : ‖S χ n‖ ≤ n := by
  unfold S
  calc ‖∑ k ∈ Icc 1 n, χ k‖ ≤ ∑ k ∈ Icc 1 n, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = n := by simp

/-- The mean value `m = S(q)/q`. -/
noncomputable def mean : ℂ := S χ q / q

lemma norm_mean_le : ‖mean χ‖ ≤ 1 := by
  unfold mean
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [norm_div, Complex.norm_natCast, div_le_one hq]
  exact norm_S_le χ q

lemma S_qK (K : ℕ) : S χ (q * K) = mean χ * ((q * K : ℕ) : ℂ) := by
  have h := S_add_mul χ 0 K
  rw [zero_add, S_zero, zero_add] at h
  rw [h, mean]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast
  field_simp

lemma norm_S_sub_le (n : ℕ) : ‖S χ n - mean χ * n‖ ≤ 2 * ((q : ℝ) - 1) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < q ∧ n = r + q * j :=
    ⟨n % q, n / q, Nat.mod_lt n hqpos, (Nat.mod_add_div n q).symm⟩
  have h1 : S χ (r + q * j) - mean χ * ((r + q * j : ℕ) : ℂ) = S χ r - mean χ * r := by
    rw [S_add_mul]
    unfold mean
    push_cast
    field_simp
    ring
  rw [h1]
  have hr' : (r : ℝ) ≤ q - 1 := by
    have : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
    linarith
  have h2 : ‖mean χ * (r : ℂ)‖ ≤ r := by
    rw [norm_mul, Complex.norm_natCast]
    calc ‖mean χ‖ * (r : ℝ) ≤ 1 * r :=
          mul_le_mul_of_nonneg_right (norm_mean_le χ) (Nat.cast_nonneg r)
      _ = r := one_mul _
  calc ‖S χ r - mean χ * r‖ ≤ ‖S χ r‖ + ‖mean χ * r‖ := norm_sub_le _ _
    _ ≤ r + r := add_le_add (norm_S_le χ r) h2
    _ ≤ 2 * ((q : ℝ) - 1) := by linarith

/-- `R(t) = S(⌊t⌋) - m t`. -/
noncomputable def R (t : ℝ) : ℂ := S χ ⌊t⌋₊ - mean χ * t

lemma norm_R_le {t : ℝ} (ht : 0 ≤ t) : ‖R χ t‖ ≤ 2 * q := by
  unfold R
  have h1 := norm_S_sub_le χ ⌊t⌋₊
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have hfl2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have h : S χ ⌊t⌋₊ - mean χ * t =
      (S χ ⌊t⌋₊ - mean χ * (⌊t⌋₊ : ℕ)) - mean χ * ((t - ⌊t⌋₊ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h]
  have h2 : ‖mean χ * ((t - ⌊t⌋₊ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖mean χ‖ * (t - ⌊t⌋₊) ≤ 1 * 1 :=
          mul_le_mul (norm_mean_le χ) (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  calc _ ≤ ‖S χ ⌊t⌋₊ - mean χ * (⌊t⌋₊ : ℕ)‖ + ‖mean χ * ((t - ⌊t⌋₊ : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ((q : ℝ) - 1) + 1 := add_le_add h1 h2
    _ ≤ 2 * q := by linarith

lemma measurable_R : Measurable (R χ) := by
  unfold R
  have h1 : Measurable (fun t : ℝ => S χ ⌊t⌋₊) :=
    (measurable_from_nat (f := S χ)).comp Nat.measurable_floor
  have h2 : Measurable (fun t : ℝ => mean χ * (t : ℂ)) :=
    measurable_const.mul Complex.measurable_ofReal
  exact h1.sub h2

/-- Head and tail of the coefficients at `M`. -/
noncomputable def hd (M n : ℕ) : ℂ := if n ≤ M then χ n else 0

noncomputable def tl (M n : ℕ) : ℂ := if M < n then χ n else 0

lemma hd_add_tl (M : ℕ) : (fun n : ℕ => χ n) = hd χ M + tl χ M := by
  funext n
  simp only [Pi.add_apply, hd, tl]
  by_cases h : n ≤ M
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · rw [if_neg h, if_pos (not_le.mp h), zero_add]

lemma norm_hd_le (M n : ℕ) : ‖hd χ M n‖ ≤ 1 := by
  unfold hd
  split_ifs
  · exact χ.norm_le_one _
  · simp

lemma norm_tl_le (M n : ℕ) : ‖tl χ M n‖ ≤ 1 := by
  unfold tl
  split_ifs
  · exact χ.norm_le_one _
  · simp

lemma sum_tl_of_le {M n : ℕ} (h : n ≤ M) : ∑ k ∈ Icc 1 n, tl χ M k = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k ≤ M := (Finset.mem_Icc.mp hk).2.trans h
  simp [tl, not_lt.mpr hk']

lemma sum_tl_of_ge {M n : ℕ} (h : M ≤ n) : ∑ k ∈ Icc 1 n, tl χ M k = S χ n - S χ M := by
  induction n, h using Nat.le_induction with
  | base => rw [sum_tl_of_le χ le_rfl, sub_self]
  | succ n hMn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, S_succ]
    have h' : M < n + 1 := by omega
    simp only [tl, if_pos h']
    ring

/-- The bound on the open half-plane `σ > 1`. -/
theorem bound_gt_one (σ τ : ℝ) (hσ : 1 < σ) (hτ : 1 ≤ |τ|) :
    ‖LSeries (fun n : ℕ => χ n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      5 * Real.log ((q : ℝ) * (|τ| + 2)) := by
  set s : ℂ := (σ : ℂ) + (τ : ℂ) * I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = τ := by simp [s]
  have hqnat : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqnat
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqnat
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊|τ|⌋₊ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = q * K := ⟨_, rfl⟩
  have hK1 : |τ| + 1 < (K : ℝ) := by
    have := Nat.lt_floor_add_one |τ|
    rw [hK]
    push_cast
    linarith
  have hK2 : (K : ℝ) ≤ |τ| + 2 := by
    have := Nat.floor_le (abs_nonneg τ)
    rw [hK]
    push_cast
    linarith
  have hKpos : (0 : ℝ) < K := by linarith [abs_nonneg τ]
  have hMreal : (M : ℝ) = q * K := by rw [hM]; push_cast; ring
  have hMnat : 0 < M := by rw [hM]; exact Nat.mul_pos hqnat (by rw [hK]; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMnat
  have hMpos : (0 : ℝ) < M := by linarith
  have hs1 : (1 : ℝ) < s.re := by rw [hsre]; exact hσ
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre, Complex.zero_re] at this
    linarith
  have hs1' : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, hsre, Complex.one_re, Complex.zero_re] at this
    linarith
  -- summability and the split
  have hsum_hd : LSeriesSummable (hd χ M) s :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hs1 ⟨1, fun n _ => by
      rw [sub_self, Real.rpow_zero, mul_one]; exact norm_hd_le χ M n⟩
  have hsum_tl : LSeriesSummable (tl χ M) s :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hs1 ⟨1, fun n _ => by
      rw [sub_self, Real.rpow_zero, mul_one]; exact norm_tl_le χ M n⟩
  rw [hd_add_tl χ M, LSeries_add hsum_hd hsum_tl]
  -- the head
  have hhead : ‖LSeries (hd χ M) s‖ ≤ 1 + Real.log M := by
    have hfin : LSeries (hd χ M) s = ∑ n ∈ Icc 1 M, LSeries.term (hd χ M) s n := by
      unfold LSeries
      apply tsum_eq_sum
      intro n hn
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · have hn0 : n = 0 := by omega
        rw [hn0, LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega)]
        simp [hd, not_le.mpr hn]
    rw [hfin]
    calc ‖∑ n ∈ Icc 1 M, LSeries.term (hd χ M) s n‖
        ≤ ∑ n ∈ Icc 1 M, ‖LSeries.term (hd χ M) s n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 M, ((n : ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn0 : n ≠ 0 := by omega
          have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hnpos : (0 : ℝ) < n := by linarith
          rw [LSeries.norm_term_eq, if_neg hn0, hsre]
          calc ‖hd χ M n‖ / (n : ℝ) ^ σ ≤ 1 / (n : ℝ) ^ σ := by
                gcongr
                exact norm_hd_le χ M n
            _ ≤ 1 / (n : ℝ) :=
                one_div_le_one_div_of_le hnpos (Real.self_le_rpow_of_one_le hnr hσ.le)
            _ = (n : ℝ)⁻¹ := one_div _
      _ = (harmonic M : ℝ) := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ 1 + Real.log M := harmonic_le_one_add_log M
  -- the tail
  have htail : ‖LSeries (tl χ M) s‖ ≤ 3 := by
    have hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖tl χ M k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
      have h0 : 0 ≤ ∑ k ∈ Icc 1 n, ‖tl χ M k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg (Nat.cast_nonneg n), one_mul]
      calc ∑ k ∈ Icc 1 n, ‖tl χ M k‖ ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => norm_tl_le χ M k
        _ = n := by simp
    have hrep := LSeries_eq_mul_integral' (tl χ M) zero_le_one hs1 hO
    have hshrink : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)) =
        ∫ t in Set.Ioi (M : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Set.Ioi_subset_Ioi hM1)
      intro t ht
      have htM : t ≤ M := not_lt.mp ht.2
      rw [sum_tl_of_le χ (Nat.floor_le_of_le htM), zero_mul]
    -- the decomposition on `t > M`
    let G : ℝ → ℂ := fun t => ((t : ℂ) - M) * (t : ℂ) ^ (-(s + 1))
    let H : ℝ → ℂ := fun t => R χ t * (t : ℂ) ^ (-(s + 1))
    have hdec : Set.EqOn (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)))
        (fun t => mean χ * G t + H t) (Set.Ioi (M : ℝ)) := by
      intro t ht
      have ht' : (M : ℝ) ≤ t := le_of_lt ht
      have hfl : M ≤ ⌊t⌋₊ := Nat.le_floor ht'
      simp only [G, H]
      rw [sum_tl_of_ge χ hfl, hM, S_qK]
      unfold R
      push_cast
      ring
    have hm1 : (-s).re < -1 := by rw [Complex.neg_re, hsre]; linarith
    have hm2 : (-(s + 1)).re < -1 := by
      rw [Complex.neg_re, Complex.add_re, hsre, Complex.one_re]; linarith
    have hIa : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt hm1 hMpos
    have hIb : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt hm2 hMpos
    have hGeq : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (-s) - (M : ℂ) * (t : ℂ) ^ (-(s + 1))) G
        (Set.Ioi (M : ℝ)) := by
      intro t ht
      have htpos : 0 < t := lt_trans hMpos ht
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
      simp only [G]
      rw [show -(s + 1) = -s + (-1) by ring, cpow_add _ _ htne, cpow_neg_one]
      field_simp
    have hIab : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) - (M : ℂ) * (t : ℂ) ^ (-(s + 1)))
        (Set.Ioi (M : ℝ)) :=
      Integrable.sub hIa (Integrable.const_mul hIb _)
    have hGint : IntegrableOn G (Set.Ioi (M : ℝ)) := hIab.congr_fun hGeq measurableSet_Ioi
    have hHint : IntegrableOn H (Set.Ioi (M : ℝ)) :=
      Integrable.bdd_mul hIb (measurable_R χ).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          norm_R_le χ (le_of_lt (lt_trans hMpos ht)))
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMnat.ne'
    have hIG : ∫ t in Set.Ioi (M : ℝ), G t = (M : ℂ) * (M : ℂ) ^ (-s) / (s * (s - 1)) := by
      rw [← setIntegral_congr_fun measurableSet_Ioi hGeq,
        integral_sub hIa (Integrable.const_mul hIb _), integral_const_mul,
        integral_Ioi_cpow_of_lt hm1 hMpos, integral_Ioi_cpow_of_lt hm2 hMpos]
      rw [show -(s + 1) + 1 = -s by ring]
      have hc : ((M : ℝ) : ℂ) = (M : ℂ) := Complex.ofReal_natCast M
      rw [hc, cpow_add _ _ hMne, cpow_one]
      have hs2 : -s + 1 ≠ 0 := by
        intro h
        apply hs1'
        linear_combination -h
      have hs3 : -s ≠ 0 := neg_ne_zero.mpr hs0
      field_simp
      ring
    have hIH : ‖∫ t in Set.Ioi (M : ℝ), H t‖ ≤ 2 * q * ((M : ℝ) ^ (-σ) / σ) := by
      have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioi (M : ℝ))), ‖H t‖ ≤ 2 * q * t ^ (-(σ + 1)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have htpos : 0 < t := lt_trans hMpos ht
        simp only [H]
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos htpos]
        have hre2 : (-(s + 1)).re = -(σ + 1) := by
          rw [Complex.neg_re, Complex.add_re, hsre, Complex.one_re]
        rw [hre2]
        exact mul_le_mul_of_nonneg_right (norm_R_le χ htpos.le) (Real.rpow_nonneg htpos.le _)
      have hgint : Integrable (fun t : ℝ => 2 * (q : ℝ) * t ^ (-(σ + 1)))
          (volume.restrict (Set.Ioi (M : ℝ))) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hMpos).const_mul _
      calc ‖∫ t in Set.Ioi (M : ℝ), H t‖ ≤ ∫ t in Set.Ioi (M : ℝ), 2 * (q : ℝ) * t ^ (-(σ + 1)) :=
            norm_integral_le_of_norm_le hgint hb
        _ = 2 * q * ((M : ℝ) ^ (-σ) / σ) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hMpos,
              show -(σ + 1) + 1 = -σ by ring, neg_div_neg_eq]
    have hsplit_int :
        ∫ t in Set.Ioi (M : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, tl χ M k) * (t : ℂ) ^ (-(s + 1)) =
          mean χ * (∫ t in Set.Ioi (M : ℝ), G t) + ∫ t in Set.Ioi (M : ℝ), H t := by
      rw [setIntegral_congr_fun measurableSet_Ioi hdec,
        integral_add (Integrable.const_mul hGint _) hHint, integral_const_mul]
    rw [hrep, hshrink, hsplit_int, hIG]
    have heq : s * (mean χ * ((M : ℂ) * (M : ℂ) ^ (-s) / (s * (s - 1))) +
          ∫ t in Set.Ioi (M : ℝ), H t) =
        mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1) + s * ∫ t in Set.Ioi (M : ℝ), H t := by
      field_simp
    rw [heq]
    have hMpow : (M : ℝ) * (M : ℝ) ^ (-σ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : -σ ≤ -1)
      rw [Real.rpow_neg_one] at h
      calc (M : ℝ) * (M : ℝ) ^ (-σ) ≤ M * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h hMpos.le
        _ = 1 := mul_inv_cancel₀ hMpos.ne'
    have hA : ‖mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1)‖ ≤ 1 := by
      have hs1n : 1 ≤ ‖s - 1‖ := by
        have h := Complex.abs_im_le_norm (s - 1)
        rw [Complex.sub_im, hsim, Complex.one_im, sub_zero] at h
        linarith
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_natCast_cpow_of_pos hMnat,
        Complex.neg_re, hsre, div_le_one (by linarith)]
      calc ‖mean χ‖ * ((M : ℝ) * (M : ℝ) ^ (-σ)) ≤ 1 * 1 :=
            mul_le_mul (norm_mean_le χ) hMpow (by positivity) zero_le_one
        _ = 1 := one_mul 1
        _ ≤ ‖s - 1‖ := hs1n
    have hB : ‖s * ∫ t in Set.Ioi (M : ℝ), H t‖ ≤ 2 := by
      rw [norm_mul]
      have hsn : ‖s‖ ≤ σ * (1 + |τ|) := by
        have h := Complex.norm_le_abs_re_add_abs_im s
        rw [hsre, hsim, abs_of_pos (by linarith : 0 < σ)] at h
        nlinarith [abs_nonneg τ]
      have hMinv : (M : ℝ) ^ (-σ) ≤ (M : ℝ)⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : -σ ≤ -1)
        rwa [Real.rpow_neg_one] at h
      have hσpos : 0 < σ := by linarith
      calc ‖s‖ * ‖∫ t in Set.Ioi (M : ℝ), H t‖
          ≤ (σ * (1 + |τ|)) * (2 * q * ((M : ℝ) ^ (-σ) / σ)) :=
            mul_le_mul hsn hIH (norm_nonneg _) (by positivity)
        _ = 2 * q * (1 + |τ|) * (M : ℝ) ^ (-σ) := by
            field_simp
        _ ≤ 2 * q * (1 + |τ|) * (M : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_left hMinv
            positivity
        _ ≤ 2 * M * (M : ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hMpos.le)
            rw [hMreal]
            nlinarith
        _ = 2 := by field_simp
    calc ‖mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1) + s * ∫ t in Set.Ioi (M : ℝ), H t‖
        ≤ ‖mean χ * ((M : ℂ) * (M : ℂ) ^ (-s)) / (s - 1)‖ +
            ‖s * ∫ t in Set.Ioi (M : ℝ), H t‖ := norm_add_le _ _
      _ ≤ 1 + 2 := add_le_add hA hB
      _ = 3 := by norm_num
  -- the numerics
  have hlogM : Real.log M ≤ Real.log q + Real.log (|τ| + 2) := by
    rw [hMreal, Real.log_mul hqpos.ne' hKpos.ne']
    have := Real.log_le_log hKpos hK2
    linarith
  have hlog3 : 1 ≤ Real.log (|τ| + 2) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith [abs_nonneg τ]
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  rw [Real.log_mul hqpos.ne' (by positivity)]
  calc ‖LSeries (hd χ M) s + LSeries (tl χ M) s‖
      ≤ ‖LSeries (hd χ M) s‖ + ‖LSeries (tl χ M) s‖ := norm_add_le _ _
    _ ≤ (1 + Real.log M) + 3 := add_le_add hhead htail
    _ ≤ 5 * (Real.log q + Real.log (|τ| + 2)) := by linarith

/-- The passage to `σ = 1`: a bound on the open half-plane `σ > 1` at height `τ ≠ 0` passes to
`LFunction χ (1 + iτ)` by continuity. -/
theorem sigma_one_step (τ : ℝ) (hτ : τ ≠ 0) (B : ℝ)
    (h : ∀ σ : ℝ, 1 < σ → ‖LSeries (fun n : ℕ => χ n) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ B) :
    ‖DirichletCharacter.LFunction χ (((1 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ B := by
  have hne : ((1 : ℝ) : ℂ) + (τ : ℂ) * I ≠ 1 := by
    intro h1
    have := congrArg Complex.im h1
    simp at this
    exact hτ this
  have hc : ContinuousAt (DirichletCharacter.LFunction χ) (((1 : ℝ) : ℂ) + (τ : ℂ) * I) :=
    (DirichletCharacter.differentiableAt_LFunction χ _ (Or.inl hne)).continuousAt
  have hlin : Tendsto (fun σ : ℝ => (σ : ℂ) + (τ : ℂ) * I) (𝓝[>] (1 : ℝ))
      (𝓝 (((1 : ℝ) : ℂ) + (τ : ℂ) * I)) :=
    ((continuous_ofReal.add continuous_const).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hg := (hc.tendsto.comp hlin).norm
  refine le_of_tendsto hg ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hre : 1 < ((σ : ℂ) + (τ : ℂ) * I).re := by simpa using hσ
  simp only [Function.comp_apply]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
  exact h σ hσ

end chars

/-- **LRight** (n25). -/
theorem main : ArcsMSPlan.LRight := by
  intro q _ χ σ τ hσ hτ
  rcases hσ.lt_or_eq with hσ' | hσ'
  · have hre : 1 < ((σ : ℂ) + (τ : ℂ) * I).re := by simpa using hσ'
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    exact bound_gt_one χ σ τ hσ' hτ
  · subst hσ'
    have hτ0 : τ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hτ
      norm_num at hτ
    exact sigma_one_step χ τ hτ0 _ (fun σ hσ => bound_gt_one χ σ τ hσ hτ)

end LRight730
