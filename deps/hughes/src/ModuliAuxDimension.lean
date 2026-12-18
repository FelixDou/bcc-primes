import Mathlib
import ModuliDefs

set_option autoImplicit false
noncomputable section
namespace ModuliAux
local instance (p : Prop) : Decidable p := Classical.propDecidable p
open Finset

/-- Odd primes in the exact half-open interval needed by Dim. -/
noncomputable def oddInterval (w z : ℝ) : Finset ℕ :=
  (FundLemma.primesLT z).filter (fun q => w ≤ (q : ℝ) ∧ 3 ≤ q)

/-- One explicit, uniform dimension constant. -/
noncomputable def dimensionK (C : ℝ) : ℝ :=
  Real.exp (C / Real.log 2 + (4 : ℝ) / 3)

lemma log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

/-- Membership for the frozen strict prime cutoff. -/
lemma mem_primesLT_iff (z : ℝ) (q : ℕ) :
    q ∈ FundLemma.primesLT z ↔ q.Prime ∧ (q : ℝ) < z := by
  simp only [FundLemma.primesLT, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hq, hp⟩
    exact ⟨hp, (Nat.lt_ceil).mp hq⟩
  · rintro ⟨hp, hq⟩
    exact ⟨(Nat.lt_ceil).mpr hq, hp⟩

/-- Membership for the frozen band with its included upper endpoint. -/
lemma mem_band_iff (c a : ℝ) (q : ℕ) :
    q ∈ Moduli.band c a ↔
      q.Prime ∧ Real.exp a < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (c * a) := by
  simp only [Moduli.band, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (le_of_lt (Real.exp_pos (c * a)))]
  tauto

lemma mem_oddInterval_iff (w z : ℝ) (q : ℕ) :
    q ∈ oddInterval w z ↔
      q.Prime ∧ 3 ≤ q ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
  simp only [oddInterval, Finset.mem_filter, mem_primesLT_iff]
  tauto

lemma primesLT_mono {w z : ℝ} (hwz : w ≤ z) :
    FundLemma.primesLT w ⊆ FundLemma.primesLT z := by
  intro q hq
  rcases (mem_primesLT_iff w q).mp hq with ⟨hp, hqw⟩
  exact (mem_primesLT_iff z q).mpr ⟨hp, lt_of_lt_of_le hqw hwz⟩

lemma prime_factor_pos (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {q : ℕ} (hp : q.Prime) : 0 < 1 - g q := by
  by_cases hq : q = 2
  · subst q
    simp [hg2]
  · have hq3 : 3 ≤ q := by
      have hq2 : 2 ≤ q := hp.two_le
      omega
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hi : (1 : ℝ) / ((q : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hupper := (hg q hp hq3)
    linarith

lemma V_pos (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1)) (t : ℝ) :
    0 < FundLemma.V g t := by
  unfold FundLemma.V
  apply Finset.prod_pos
  intro q hq
  exact prime_factor_pos g hg2 hg ((mem_primesLT_iff t q).mp hq).1

/-- Scalar logarithm estimate from log(t) <= t-1. -/
lemma neg_log_factor_le (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {q : ℕ} (hp : q.Prime) (hq3 : 3 ≤ q) :
    -Real.log (1 - g q) ≤ 1 / ((q : ℝ) - 2) := by
  have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hq2 : 0 < (q : ℝ) - 2 := by linarith
  have hx : 0 < 1 - g q := prime_factor_pos g hg2 hg hp
  have hprod : g q * ((q : ℝ) - 1) ≤ 1 :=
    (le_div_iff₀ hq1).mp (hg q hp hq3)
  have hinv : (1 : ℝ) / (1 - g q) ≤
      ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    apply (div_le_div_iff₀ hx hq2).mpr
    nlinarith
  have hlog : -Real.log (1 - g q) ≤ (1 : ℝ) / (1 - g q) - 1 := by
    simpa only [one_div, Real.log_inv] using
      (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hx))
  calc
    -Real.log (1 - g q) ≤ (1 : ℝ) / (1 - g q) - 1 := hlog
    _ ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2) - 1 := sub_le_sub_right hinv 1
    _ = 1 / ((q : ℝ) - 2) := by
      field_simp [ne_of_gt hq2]
      <;> ring

/-- Exact product/log identity, including primes equal to w and excluding those equal to z. -/
lemma log_ratio_identity (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w < z) :
    Real.log (FundLemma.V g w / FundLemma.V g z) =
      ∑ q ∈ oddInterval w z, -Real.log (1 - g q) := by
  have hpw : ∀ q ∈ FundLemma.primesLT w, 1 - g q ≠ 0 := by
    intro q hq
    exact ne_of_gt (prime_factor_pos g hg2 hg ((mem_primesLT_iff w q).mp hq).1)
  have hpz : ∀ q ∈ FundLemma.primesLT z, 1 - g q ≠ 0 := by
    intro q hq
    exact ne_of_gt (prime_factor_pos g hg2 hg ((mem_primesLT_iff z q).mp hq).1)
  have hsub := primesLT_mono (le_of_lt hwz)
  have hsum := Finset.sum_sdiff (f := fun q => Real.log (1 - g q)) hsub
  have hfilter : oddInterval w z =
      (FundLemma.primesLT z \ FundLemma.primesLT w).filter (fun q => 3 ≤ q) := by
    ext q
    simp only [oddInterval, Finset.mem_filter, Finset.mem_sdiff, mem_primesLT_iff]
    constructor
    · rintro ⟨⟨hp, hqz⟩, hqw, hq3⟩
      exact ⟨⟨⟨hp, hqz⟩, by rintro ⟨_, hlt⟩; linarith⟩, hq3⟩
    · rintro ⟨⟨⟨hp, hqz⟩, hn⟩, hq3⟩
      exact ⟨⟨hp, hqz⟩, by by_contra h; exact hn ⟨hp, lt_of_not_ge h⟩, hq3⟩
  have heq : (∑ q ∈ oddInterval w z, Real.log (1 - g q)) =
      ∑ q ∈ FundLemma.primesLT z \ FundLemma.primesLT w, Real.log (1 - g q) := by
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hq3 : 3 ≤ q
    · simp [hq3]
    · have hp := ((mem_primesLT_iff z q).mp (Finset.mem_sdiff.mp hq).1).1
      have hq2 : q = 2 := by have := hp.two_le; omega
      simp [hq3, hq2, hg2]
  rw [Real.log_div (ne_of_gt (V_pos g hg2 hg w)) (ne_of_gt (V_pos g hg2 hg z))]
  unfold FundLemma.V
  rw [Real.log_prod hpw, Real.log_prod hpz, Finset.sum_neg_distrib, heq]
  linarith

/-- Explicit finite odd-integer telescope. -/
lemma odd_correction_sum_range (N : ℕ) :
    (∑ j ∈ Finset.range N,
      ((1 : ℝ) / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3))) =
      1 - 1 / (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf

/-- Telescoping correction over every integer, so parity is unnecessary. -/
lemma correction_sum_Icc (N : ℕ) (hN : 2 ≤ N) :
    (∑ q ∈ Finset.Icc 3 N, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) =
      3 / 2 - 1 / ((N : ℝ) - 1) - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hset : Finset.Icc 3 (N + 1) = insert (N + 1) (Finset.Icc 3 N) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), ih]
    push_cast
    have heq : (N : ℝ) + 1 - 2 = (N : ℝ) - 1 := by ring
    have heq2 : (N : ℝ) + 1 - 1 = (N : ℝ) := by ring
    rw [heq, heq2]
    ring

/-- A finite subset of integers at least 3 has correction at most 3/2. -/
lemma correction_sum_le_three_halves (s : Finset ℕ)
    (hs : ∀ q ∈ s, 3 ≤ q) :
    (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤ 3 / 2 := by
  let N := max 2 (s.sup id)
  have hN : 2 ≤ N := le_max_left _ _
  have hsub : s ⊆ Finset.Icc 3 N := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨hs q hq,
      (Finset.le_sup (f := id) hq).trans (le_max_right _ _)⟩
  have hsum : (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤
      ∑ q ∈ Finset.Icc 3 N, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hqr : (3 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [correction_sum_Icc N hN] at hsum
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ (1 : ℝ) / ((N : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have h2 : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith

/-- Restricting the correction to odd primes improves 3/2 to 1. -/
lemma prime_correction_sum_le_one (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q) :
    (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) ≤ 1 := by
  let f : ℕ → ℕ := fun q => q / 2 - 1
  let T : ℕ → ℝ := fun j => 1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 3)
  have hrep : ∀ q ∈ s, q = 2 * f q + 3 := by
    intro q hq
    have hp := (hs q hq).1
    have hq3 := (hs q hq).2
    have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    dsimp [f]
    omega
  have hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b := by
    intro a ha b hb hab
    rw [hrep a ha, hrep b hb, hab]
  have hsub : s.image f ⊆ Finset.range (s.sup id + 1) := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    have hqmax : q ≤ s.sup id := Finset.le_sup (f := id) hq
    have hqrep := hrep q hq
    simp only [Finset.mem_range]
    omega
  have hsum : (∑ q ∈ s, ((1 : ℝ) / ((q : ℝ) - 2) - 1 / (q : ℝ))) =
      ∑ j ∈ s.image f, T j := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro q hq
    have hqr : (q : ℝ) = 2 * (f q : ℝ) + 3 := by exact_mod_cast hrep q hq
    rw [hqr]
    dsimp [T]
    congr 2 <;> ring
  rw [hsum]
  calc
    (∑ j ∈ s.image f, T j) ≤ ∑ j ∈ Finset.range (s.sup id + 1), T j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      dsimp [T]
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 - 1 / (2 * ((s.sup id + 1 : ℕ) : ℝ) + 1) :=
      odd_correction_sum_range _
    _ ≤ 1 := sub_le_self _ (by positivity)

/-- At most one natural number can equal a fixed real w.
This proves the exact-prime endpoint cost without a continuity argument. -/
lemma endpoint_reciprocal_sum_le_third (s : Finset ℕ) (w : ℝ)
    (hs : ∀ q ∈ s, (q : ℝ) = w ∧ 3 ≤ q) :
    (∑ q ∈ s, (1 : ℝ) / q) ≤ 1 / 3 := by
  by_cases hne : s.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have heq : s = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        have heqreal : (q : ℝ) = (p : ℝ) := (hs q hq).1.trans (hs p hp).1.symm
        exact_mod_cast heqreal
      · rintro rfl
        exact hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).2
    rw [heq, Finset.sum_singleton]
    exact one_div_le_one_div_of_le (by norm_num) hp3
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- Transfer BandEst to the exact half-open interval, paying at most 1/3. -/
lemma interval_reciprocal_sum_le (C : ℝ) (hC : 0 ≤ C)
    (hBand : ∀ c : ℝ, 1 ≤ c → ∀ a : ℝ, Real.log 2 ≤ a →
      |Moduli.Vsum c a - Real.log c| ≤ C / a)
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w < z) :
    (∑ q ∈ oddInterval w z, (1 : ℝ) / q) ≤
      Real.log (Real.log z / Real.log w) + C / Real.log 2 + 1 / 3 := by
  have hwpos : 0 < w := by linarith
  have hzpos : 0 < z := by linarith
  have hwlog2 : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hwlog : 0 < Real.log w := lt_of_lt_of_le log_two_pos hwlog2
  have hwzlog : Real.log w < Real.log z := Real.log_lt_log hwpos hwz
  let c : ℝ := Real.log z / Real.log w
  have hc : 1 ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ hwlog).mpr
    linarith
  have hexpw : Real.exp (Real.log w) = w := Real.exp_log hwpos
  have hexpz : Real.exp (c * Real.log w) = z := by
    dsimp [c]
    rw [div_mul_cancel₀ _ (ne_of_gt hwlog), Real.exp_log hzpos]
  let s := oddInterval w z
  let t : Finset ℕ := s.filter (fun q : ℕ => w < (q : ℝ))
  let e : Finset ℕ := s.filter (fun q : ℕ => ¬ w < (q : ℝ))
  have htB : t ⊆ Moduli.band c (Real.log w) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqs, hwq⟩
    rcases (mem_oddInterval_iff w z q).mp hqs with ⟨hp, hq3, hqlo, hqhi⟩
    apply (mem_band_iff c (Real.log w) q).mpr
    exact ⟨hp, by simpa only [hexpw] using hwq,
      by simpa only [hexpz] using le_of_lt hqhi⟩
  have htSum : (∑ q ∈ t, (1 : ℝ) / q) ≤ Moduli.Vsum c (Real.log w) := by
    unfold Moduli.Vsum
    apply Finset.sum_le_sum_of_subset_of_nonneg htB
    intro q hq hqt
    positivity
  have heSum : (∑ q ∈ e, (1 : ℝ) / q) ≤ 1 / 3 := by
    apply endpoint_reciprocal_sum_le_third e w
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqs, hnot⟩
    rcases (mem_oddInterval_iff w z q).mp hqs with ⟨hp, hq3, hqlo, hqhi⟩
    exact ⟨le_antisymm (le_of_not_gt hnot) hqlo, hq3⟩
  have hsplit : (∑ q ∈ t, (1 : ℝ) / q) + (∑ q ∈ e, (1 : ℝ) / q) =
      ∑ q ∈ s, (1 : ℝ) / q := by
    dsimp [t, e]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hqlo : w < (q : ℝ) <;> simp [hqlo]
  have hBandUp : Moduli.Vsum c (Real.log w) - Real.log c ≤ C / Real.log w :=
    (abs_le.mp (hBand c hc (Real.log w) hwlog2)).2
  have hCdiv : C / Real.log w ≤ C / Real.log 2 := by
    apply (div_le_div_iff₀ hwlog log_two_pos).mpr
    exact mul_le_mul_of_nonneg_left hwlog2 hC
  change (∑ q ∈ s, (1 : ℝ) / q) ≤ Real.log c + C / Real.log 2 + 1 / 3
  linarith

lemma log_ratio_le (C : ℝ) (hC : 0 ≤ C)
    (hBand : ∀ c : ℝ, 1 ≤ c → ∀ a : ℝ, Real.log 2 ≤ a →
      |Moduli.Vsum c a - Real.log c| ≤ C / a)
    (g : ℕ → ℝ) (hg2 : g 2 = 0)
    (hg : ∀ q, q.Prime → 3 ≤ q →
      g q ≤ 1 / ((q : ℝ) - 1))
    {w z : ℝ} (hw : 2 ≤ w) (hwz : w < z) :
    Real.log (FundLemma.V g w / FundLemma.V g z) ≤
      Real.log (Real.log z / Real.log w) +
        (C / Real.log 2 + (4 : ℝ) / 3) := by
  let s := oddInterval w z
  have hpoint : (∑ q ∈ s, -Real.log (1 - g q)) ≤
      ∑ q ∈ s, ((1 : ℝ) / q + (1 / ((q : ℝ) - 2) - 1 / q)) := by
    apply Finset.sum_le_sum
    intro q hq
    rcases (mem_oddInterval_iff w z q).mp hq with ⟨hp, hq3, hlo, hhi⟩
    have hb := neg_log_factor_le g hg2 hg hp hq3
    convert hb using 1 <;> ring
  have hcorrection := prime_correction_sum_le_one s (by
    intro q hq
    rcases (mem_oddInterval_iff w z q).mp hq with ⟨hp, hq3, hlo, hhi⟩
    exact ⟨hp, hq3⟩)
  have hband := interval_reciprocal_sum_le C hC hBand hw hwz
  rw [Finset.sum_add_distrib] at hpoint
  rw [log_ratio_identity g hg2 hg hw hwz]
  dsimp [s] at hpoint hcorrection
  linarith

lemma dimensionK_ge_one {C : ℝ} (hC : 0 ≤ C) : 1 ≤ dimensionK C := by
  have hnonneg : 0 ≤ C / Real.log 2 + (4 : ℝ) / 3 := by
    have hlog := log_two_pos
    positivity
  have hexp := Real.exp_le_exp.mpr hnonneg
  simpa only [Real.exp_zero, dimensionK] using hexp

/-- Explicit-witness version. The main algebra after the helper lemmas is here. -/
theorem dimension_with_constant (C : ℝ) (hC : 0 ≤ C)
    (hBand : ∀ c : ℝ, 1 ≤ c → ∀ a : ℝ, Real.log 2 ≤ a →
      |Moduli.Vsum c a - Real.log c| ≤ C / a) :
    1 ≤ dimensionK C ∧
      ∀ g : ℕ → ℝ, g 2 = 0 →
        (∀ q, q.Prime → 3 ≤ q →
          g q ≤ 1 / ((q : ℝ) - 1)) →
        ∀ z : ℝ, 2 ≤ z → FundLemma.Dim g 1 (dimensionK C) z := by
  refine ⟨dimensionK_ge_one hC, ?_⟩
  intro g hg2 hg z hz w hw hwz
  have hwpos : 0 < w := by linarith
  have hzpos : 0 < z := by linarith
  have hwlog : 0 < Real.log w :=
    lt_of_lt_of_le log_two_pos (Real.log_le_log (by norm_num) hw)
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hcpos : 0 < Real.log z / Real.log w := div_pos hzlog hwlog
  have hvw : 0 < FundLemma.V g w := V_pos g hg2 hg w
  have hvz : 0 < FundLemma.V g z := V_pos g hg2 hg z
  have hquotpos : 0 < FundLemma.V g w / FundLemma.V g z := div_pos hvw hvz
  have hlog := log_ratio_le C hC hBand g hg2 hg hw hwz
  have hratio : FundLemma.V g w / FundLemma.V g z ≤
      dimensionK C * (Real.log z / Real.log w) := by
    calc
      FundLemma.V g w / FundLemma.V g z =
          Real.exp (Real.log (FundLemma.V g w / FundLemma.V g z)) :=
        (Real.exp_log hquotpos).symm
      _ ≤ Real.exp (Real.log (Real.log z / Real.log w) +
          (C / Real.log 2 + (4 : ℝ) / 3)) := Real.exp_le_exp.mpr hlog
      _ = dimensionK C * (Real.log z / Real.log w) := by
        rw [Real.exp_add, Real.exp_log hcpos]
        unfold dimensionK
        ring
  have hfinal := (div_le_iff₀ hvz).mp hratio
  simpa only [Real.rpow_one] using hfinal

/-- The exact stronger statement requested, under the fresh namespace. -/
theorem bandEst_implies_dim :
    Moduli.BandEst → ∃ K : ℝ, 1 ≤ K ∧
      ∀ g : ℕ → ℝ, g 2 = 0 →
        (∀ q, q.Prime → 3 ≤ q →
          g q ≤ 1 / ((q : ℝ) - 1)) →
        ∀ z : ℝ, 2 ≤ z → FundLemma.Dim g 1 K z := by
  rintro ⟨C, hC, hBand⟩
  exact ⟨dimensionK C, dimension_with_constant C hC hBand⟩


/-- Any set of primes may be omitted, and the prime 2 is always omitted. -/
def prunedDensity (P : ℕ → Prop) (q : ℕ) : ℝ :=
  if q = 2 ∨ P q then 0 else 1 / ((q : ℝ) - 1)

lemma prunedDensity_two (P : ℕ → Prop) : prunedDensity P 2 = 0 := by
  simp [prunedDensity]

lemma prunedDensity_le (P : ℕ → Prop) {q : ℕ} (hq : 3 ≤ q) :
    prunedDensity P q ≤ 1 / ((q : ℝ) - 1) := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold prunedDensity
  split_ifs
  · exact div_nonneg (by norm_num) (by linarith)
  · exact le_refl _

lemma prunedDensity_admissible (P : ℕ → Prop) {q : ℕ} (hp : q.Prime) :
    0 ≤ prunedDensity P q ∧ prunedDensity P q < 1 := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  by_cases hq : q = 2
  · subst q
    simp [prunedDensity]
  · have hq3 : 3 ≤ q := by have := hp.two_le; omega
    have hq3r : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    constructor
    · unfold prunedDensity
      split_ifs
      · exact le_refl _
      · exact div_nonneg (by norm_num) (by linarith)
    · exact lt_of_le_of_lt (prunedDensity_le P hq3)
        ((div_lt_one (by linarith : 0 < (q : ℝ) - 1)).mpr (by linarith))

/-- A single constant before all omission predicates and all real cutoffs. -/
theorem bandEst_implies_pruned_densities (hBand : Moduli.BandEst) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : ℕ → Prop) (z : ℝ), 2 ≤ z →
      FundLemma.Dim (prunedDensity P) 1 K z := by
  obtain ⟨K, hK, hdim⟩ := bandEst_implies_dim hBand
  refine ⟨K, hK, ?_⟩
  intro P z hz
  exact hdim (prunedDensity P) (prunedDensity_two P)
    (fun _ _ hq => prunedDensity_le P hq) z hz

end ModuliAux
