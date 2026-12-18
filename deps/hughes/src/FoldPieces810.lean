import ArcsFoldPlan

open Complex Real Finset MeasureTheory

namespace FoldProof810

lemma band_mem_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : ArcsFold.Dirty.Data} {hX : X.K = K0} {k : ArcsFold.Dirty.Kern}
    (hB : ArcsFold.Engine.BHyp K0 hK0 c κ Cflat cY L X hX k)
    {i : Fin X.K} {p : ℕ} (hp : p ∈ ArcsFold.Dirty.P X i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp' := (Finset.mem_filter.mp hp).1
  rw [hB.1 i] at hp'
  rcases Finset.mem_filter.mp hp' with ⟨hr, hpr, hlo⟩
  exact ⟨hpr, hlo, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩

lemma dyadic_pos (w : ℝ) (n : ℕ) : 0 < (2 : ℝ) ^ n * Real.exp w := by positivity

lemma log_dyadic (w : ℝ) (n : ℕ) :
    Real.log ((2 : ℝ) ^ n * Real.exp w) = (n : ℝ) * Real.log 2 + w := by
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]

lemma dyadic_partition {w c : ℝ} (hw : 1 ≤ w) (hc : 2 ≤ c)
    (A : Finset ℕ) (hA : ∀ p ∈ A, Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * w)) :
    let pv : ℕ → ℝ := fun n => (2 : ℝ) ^ n * Real.exp w
    let ps : ℕ → Finset ℕ := fun n => A.filter (fun (p : ℕ) => pv n ≤ (p : ℝ) ∧ (p : ℝ) < 2 * pv n)
    ∃ J : Finset ℕ,
      (J.card : ℝ) ≤ 2 * c * w ∧ A = J.biUnion ps ∧
      (∀ n ∈ J, ∀ m ∈ J, n ≠ m → Disjoint (ps n) (ps m)) ∧
      ∀ n ∈ J, Real.log (pv n) ≤ c * w := by
  classical
  dsimp only
  let d := (c - 1) * w / Real.log 2
  let J := Finset.range (⌊d⌋₊ + 1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    exact this
  have hcw : 0 ≤ (c - 1) * w := mul_nonneg (by linarith) (by linarith)
  have hd : 0 ≤ d := div_nonneg hcw hl2.le
  have hdle : d ≤ 2 * (c - 1) * w := by
    apply (div_le_iff₀ hl2).mpr
    nlinarith [mul_nonneg hcw (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
  have hJ : ∀ n ∈ J, (n : ℝ) ≤ d := by
    intro n hn
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).trans (Nat.floor_le hd)
  have hlog : ∀ n ∈ J, Real.log ((2 : ℝ) ^ n * Real.exp w) ≤ c * w := by
    intro n hn
    rw [log_dyadic]
    have := (le_div_iff₀ hl2).mp (hJ n hn)
    linarith
  have hdis : ∀ n m : ℕ, n ≠ m →
      Disjoint (A.filter (fun (p : ℕ) => (2 : ℝ) ^ n * Real.exp w ≤ (p : ℝ) ∧
        (p : ℝ) < 2 * ((2 : ℝ) ^ n * Real.exp w)))
        (A.filter (fun (p : ℕ) => (2 : ℝ) ^ m * Real.exp w ≤ (p : ℝ) ∧
        (p : ℝ) < 2 * ((2 : ℝ) ^ m * Real.exp w))) := by
    intro n m hne
    apply Finset.disjoint_left.mpr
    intro p hpn hpm
    have hn := (Finset.mem_filter.mp hpn).2
    have hm := (Finset.mem_filter.mp hpm).2
    have key : ∀ a b : ℕ, a < b → 2 * ((2 : ℝ) ^ a * Real.exp w) ≤ (2 : ℝ) ^ b * Real.exp w := by
      intro a b hab
      have hh := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.succ_le_of_lt hab)
      have := mul_le_mul_of_nonneg_right hh (Real.exp_pos w).le
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
    rcases lt_or_gt_of_ne hne with hnm | hmn
    · exact (not_lt_of_ge (key n m hnm |>.trans hm.1)) hn.2
    · exact (not_lt_of_ge (key m n hmn |>.trans hn.1)) hm.2
  refine ⟨J, ?_, ?_, fun n _ m _ hne => hdis n m hne, hlog⟩
  · simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have := Nat.floor_le hd
    nlinarith
  · apply Finset.ext
    intro p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp
      have hp0 : 0 < (p : ℝ) := (Real.exp_pos w).trans (hA p hp).1
      have hpl : w < Real.log (p : ℝ) := by
        simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos w) (hA p hp).1
      have hpu : Real.log (p : ℝ) ≤ c * w := by
        simpa only [Real.log_exp] using Real.log_le_log hp0 (hA p hp).2
      let r := (Real.log (p : ℝ) - w) / Real.log 2
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hrd : r ≤ d := (div_le_div_iff_of_pos_right hl2).mpr (by nlinarith)
      refine ⟨⌊r⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hrd)), hp, ?_, ?_⟩
      · apply (Real.log_le_log_iff (dyadic_pos w _) hp0).mp
        rw [log_dyadic]
        have := (le_div_iff₀ hl2).mp (Nat.floor_le hr)
        linarith
      · apply (Real.log_lt_log_iff hp0 (by positivity)).mp
        rw [Real.log_mul (by norm_num) (ne_of_gt (dyadic_pos w _)), log_dyadic]
        have := (div_lt_iff₀ hl2).mp (Nat.lt_floor_add_one r)
        nlinarith
    · rintro ⟨n, _, hp, _⟩
      exact hp

lemma cut_weight_norm {ρ : ℕ → ℂ} (hρ : ∀ p, ‖ρ p‖ ≤ 1)
    {P : ℝ} (hP : 0 < P) (p : ℕ) :
    ‖(if P ≤ (p : ℝ) then ρ p * (P : ℂ) / (p : ℂ) else 0)‖ ≤ 1 := by
  split_ifs with hp
  · have hp0 : 0 < (p : ℝ) := hP.trans_le hp
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP,
      Complex.norm_natCast]
    exact (div_le_one hp0).mpr ((mul_le_mul_of_nonneg_right (hρ p) hP.le).trans (by simpa using hp))
  · simp

lemma piece_polynomial {A : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (ρ : ℕ → ℂ) (hA : ∀ p ∈ A, P ≤ (p : ℝ)) (τ : ℝ) :
    ArcsFold.ArcsMV.Ps P A (fun (p : ℕ) => if P ≤ (p : ℝ) then ρ p * (P : ℂ) / (p : ℂ) else 0) τ =
      ∑ p ∈ A, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ) := by
  classical
  rw [ArcsFold.ArcsMV.Ps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [if_pos (hA p hp)]
  have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp

theorem pieces : ArcsFold.ArcsMJ.Pieces := by
  classical
  intro K0 hK0 c κ Cflat cY L θ X hX k hc hCf hL hB hθ ρ hρ i
  dsimp only
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlogL : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 1) hL
  have hw : 1 ≤ X.w i := by
    have := hB.2.2.1 i
    nlinarith
  obtain ⟨J, hcard, hcover, hdis, hlog⟩ := dyadic_partition hw hc (ArcsFold.Dirty.P X i)
    (fun p hp => (band_mem_bounds hB hp).2)
  refine ⟨J, hcard.trans (by nlinarith [hθ i]), hcover, hdis, ?_, ?_⟩
  · intro n hn
    have hpv := dyadic_pos (X.w i) n
    refine ⟨hpv, ?_, hlog n hn, (hlog n hn).trans (hθ i), ?_, ?_, ?_⟩
    · have hbase : L ^ Cflat ≤ Real.exp (X.w i) := by
        rw [Real.rpow_def_of_pos hL0]
        exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hB.2.2.1 i)
      have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (X.w i)).le
      nlinarith [Real.exp_pos (X.w i)]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpa, hpn⟩
      exact ⟨(band_mem_bounds hB hpa).1, hpn⟩
    · exact cut_weight_norm hρ hpv
    · intro p hp
      exact if_pos (Finset.mem_filter.mp hp).2.1
  · intro τ
    calc
      _ = ∑ n ∈ J, ∑ p ∈ (ArcsFold.Dirty.P X i).filter
            (fun (p : ℕ) => (2 : ℝ) ^ n * Real.exp (X.w i) ≤ (p : ℝ) ∧
              (p : ℝ) < 2 * ((2 : ℝ) ^ n * Real.exp (X.w i))),
            ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ) := by
          conv_lhs => rw [hcover]
          exact Finset.sum_biUnion (fun n hn m hm hne => hdis n hn m hm hne)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (piece_polynomial (dyadic_pos (X.w i) n) ρ
            (fun p hp => (Finset.mem_filter.mp hp).2.1) τ).symm


end FoldProof810
