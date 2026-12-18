import EngAsmPlan

/-! Audit evidence, local only, not for the gate: proofs of the frozen
`EngineAsm.Plan.DyadicSplit` and `EngineAsm.Plan.ScaleFit` exactly as frozen. -/

namespace EngineAsm.Audit860

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL
open Classical

theorem dyadicSplit : Plan.DyadicSplit := by
  intro X ν M N γ ξ α β η0 n hA hpart
  dsimp only
  rw [Finset.sum_filter_of_ne]
  · unfold EngSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h := hpart (aval a : ℝ) (hA a).1 (hA a).2
    have hc : ∑ j ∈ Finset.range n, ((η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) = 1 := by
      exact_mod_cast h
    rw [hc, mul_one]
  · intro j _ hj
    by_contra hne
    push Not at hne
    apply hj
    apply Finset.sum_eq_zero
    intro a _
    rw [hne a]
    simp

theorem prime_facts {X : Data} {c : ℝ}
    (hband : ∀ i : Fin X.K, X.band i =
      (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (a : Tup X) (i : Fin X.K) :
    2 ≤ (a i).val ∧ Real.exp (X.w i) < ((a i).val : ℝ) ∧
      ((a i).val : ℝ) ≤ Real.exp (c * X.w i) := by
  have hp := Finset.mem_filter.mp (a i).property
  have hb := hp.1
  rw [hband i] at hb
  have hf := Finset.mem_filter.mp hb
  refine ⟨hp.2.two_le, hf.2.2, ?_⟩
  have hn : (a i).val ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have h := Finset.mem_range.mp hf.1
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)

theorem aval_pos' (X : Data) (a : Tup X) : 0 < aval a := by
  apply Finset.prod_pos
  intro i _
  exact (Finset.mem_filter.mp (a i).property).2.pos

theorem prime_le_aval' (X : Data) (a : Tup X) (i : Fin X.K) : (a i).val ≤ aval a := by
  apply Nat.le_of_dvd (aval_pos' X a)
  exact Finset.dvd_prod_of_mem (fun i : Fin X.K => (a i).val) (Finset.mem_univ i)

theorem aval_le_exp {X : Data} {c θ L : ℝ}
    (hband : ∀ i : Fin X.K, X.band i =
      (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hupper : ∀ i : Fin X.K, c * X.w i ≤ L ^ θ) (a : Tup X) :
    (aval a : ℝ) ≤ Real.exp ((X.K : ℝ) * L ^ θ) := by
  calc
    (aval a : ℝ) = ∏ i : Fin X.K, ((a i).val : ℝ) := by simp [aval]
    _ ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) := by
      apply Finset.prod_le_prod₀
      · intro i _; positivity
      · intro i _; exact (prime_facts hband a i).2.2
    _ = Real.exp (∑ i : Fin X.K, c * X.w i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((X.K : ℝ) * L ^ θ) := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ i : Fin X.K, c * X.w i) ≤ ∑ _i : Fin X.K, L ^ θ :=
          Finset.sum_le_sum (fun i _ => hupper i)
        _ = (X.K : ℝ) * L ^ θ := by simp

theorem active_ratio' {eta : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, (t < 1 ∨ 4 < t) → eta t = 0)
    {a Y : ℝ} (hY : 0 < Y) (ha : eta (a / Y) ≠ 0) : Y ≤ a ∧ a ≤ 4 * Y := by
  have hl : 1 ≤ a / Y := by
    by_contra h; exact ha (hsupp _ (Or.inl (lt_of_not_ge h)))
  have hu : a / Y ≤ 4 := by
    by_contra h; exact ha (hsupp _ (Or.inr (lt_of_not_ge h)))
  constructor
  · simpa using (le_div_iff₀ hY).mp hl
  · exact (div_le_iff₀ hY).mp hu

theorem scaleFit : Plan.ScaleFit := by
  intro K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX hc hκ hθ hCflat hLx hη hsupp hB
  obtain ⟨hband, hspacing, hstart, hupper⟩ := hB
  dsimp only
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hLθ : (0 : ℝ) ≤ Real.log x ^ θ := Real.rpow_nonneg hL0.le θ
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2p : (0 : ℝ) < Real.log 2 := by linarith
  have hy0 : (0 : ℝ) ≤ (K0 : ℝ) * Real.log x ^ θ / Real.log 2 := by positivity
  have hpowc : Real.exp ((K0 : ℝ) * Real.log x ^ θ) ≤
      (2 : ℝ) ^ ⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hce := Nat.le_ceil ((K0 : ℝ) * Real.log x ^ θ / Real.log 2)
    have he : (K0 : ℝ) * Real.log x ^ θ =
        Real.log 2 * ((K0 : ℝ) * Real.log x ^ θ / Real.log 2) := by
      field_simp
    calc (K0 : ℝ) * Real.log x ^ θ
        = Real.log 2 * ((K0 : ℝ) * Real.log x ^ θ / Real.log 2) := he
      _ ≤ Real.log 2 * (⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hce hlog2p.le
  have hXK : (X.K : ℝ) = (K0 : ℝ) := by rw [hX]
  have havalexp : ∀ a : Tup X, (aval a : ℝ) ≤ Real.exp ((K0 : ℝ) * Real.log x ^ θ) := by
    intro a; rw [← hXK]; exact aval_le_exp hband hupper a
  have hfirst : ∀ a : Tup X, (2 : ℝ) ≤ (aval a : ℝ) ∧
      Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) < (aval a : ℝ) := by
    intro a
    have hp := prime_facts hband a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))
    have hle : ((a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))).val : ℝ) ≤ (aval a : ℝ) := by
      exact_mod_cast prime_le_aval' X a _
    have h2 : (2 : ℝ) ≤ ((a (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))).val : ℝ) := by
      exact_mod_cast hp.1
    exact ⟨h2.trans hle, hp.2.1.trans_le hle⟩
  -- an active scale has 2^j ≤ aval a ≤ 4*2^j, hence j ≤ ceil
  have hactive : ∀ j : ℕ, (∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0) →
      j ≤ ⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ := by
    rintro j ⟨a, ha⟩
    have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hr := active_ratio' hsupp hY ha
    have h := (hr.1.trans (havalexp a)).trans hpowc
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨(hfirst a).1, (havalexp a).trans (hpowc.trans ?_)⟩
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ _)
  · intro j
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hj
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hactive j hj)), hj⟩
  · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) ?_
    rw [Finset.card_range]
    push_cast
    have hce : (⌈(K0 : ℝ) * Real.log x ^ θ / Real.log 2⌉₊ : ℝ) <
        (K0 : ℝ) * Real.log x ^ θ / Real.log 2 + 1 := Nat.ceil_lt_add_one hy0
    have hyle : (K0 : ℝ) * Real.log x ^ θ / Real.log 2 ≤ 2 * K0 * Real.log x ^ θ := by
      rw [div_le_iff₀ hlog2p]
      have : (0 : ℝ) ≤ (K0 : ℝ) * Real.log x ^ θ := by positivity
      nlinarith
    linarith
  · intro j hj
    obtain ⟨-, a, ha⟩ := Finset.mem_filter.mp hj
    have hY : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hr := active_ratio' hsupp hY ha
    have hapos : (0 : ℝ) < (aval a : ℝ) := by exact_mod_cast aval_pos' X a
    refine ⟨⟨hband, hspacing, hstart, ?_, ?_, ?_⟩, hupper, ?_, rfl, hη, hsupp, rfl⟩
    · exact Nat.floor_le (Real.rpow_nonneg hL0.le κ)
    · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · show Real.exp (X.w (Fin.cast hX.symm (⟨0, hK0⟩ : Fin K0))) ≤ 4 * (2 : ℝ) ^ j
      exact ((hfirst a).2.le.trans hr.2)
    · show Real.log ((2 : ℝ) ^ j) ≤ (K0 : ℝ) * Real.log x ^ θ
      exact (Real.log_le_log hY hr.1).trans ((Real.log_le_iff_le_exp hapos).mpr (havalexp a))

end EngineAsm.Audit860
