import AssemblyCert866
import AsmSum855

namespace EngineAsm.AssemblyHelpers866
open Filter

/-- An eventual threshold selected after nu, independent of all data. -/
theorem large_threshold (ν : ℤ) : ∃ t : ℝ, ∀ x : ℝ, t ≤ x →
    0 < x ∧ 2 ≤ Real.log x ∧ |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
  have he := (tendsto_rpow_atTop (show 0 < (1 / 6 : ℝ) by norm_num)).eventually_ge_atTop
    (|(ν : ℝ)| + 1)
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 he
  refine ⟨max (Real.exp 2) t, ?_⟩
  intro x hx
  have hexp : Real.exp 2 ≤ x := (le_max_left _ _).trans hx
  have hxp : 0 < x := (Real.exp_pos 2).trans_le hexp
  exact ⟨hxp, (Real.le_log_iff_exp_le hxp).2 hexp,
    ht x ((le_max_right _ _).trans hx)⟩

/-- A simple sufficient threshold; the strict conclusion gives room at both signs of nu. -/
theorem mn_large (a M N : ℝ) (ha : 0 ≤ a) (hM : a + 1 ≤ M) (hN : a + 1 ≤ N) :
    0 < M ∧ 0 < N ∧ a < M * N := by
  have hMp : 0 < M := by linarith
  have hNp : 0 < N := by linarith
  refine ⟨hMp, hNp, ?_⟩
  calc
    a < M := by linarith
    _ = M * 1 := by ring
    _ ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) hMp.le

/-- No finite-window hypothesis is needed: strict coefficient support is sufficient. -/
theorem support_pos (ν m k : ℤ) (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hν : |(ν : ℝ)| ≤ M * N) (hm : M < (m : ℝ)) (hk : N < (k : ℝ)) :
    0 < m * k + ν := by
  have hmk : M * N < (m : ℝ) * (k : ℝ) :=
    (mul_lt_mul_of_pos_right hm hN).trans
      (mul_lt_mul_of_pos_left hk (hM.trans hm))
  have hreal : (0 : ℝ) < (m : ℝ) * (k : ℝ) + (ν : ℝ) := by
    linarith [neg_abs_le (ν : ℝ)]
  exact_mod_cast hreal

/-- Cauchy and the Q estimate give one block bound with a constant uniform in Y. -/
theorem block_norm (z : ℂ) (M N Y P Q q L F v1 : ℝ) (K : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hL : 0 < L)
    (hVP : P ≤ (v1 ^ 2) ^ K)
    (hsq : ‖z‖ ^ 2 ≤ (5 * M * N / Y) * P * q)
    (hq : q ≤ Q * (Y * M * N) * L ^ (-F)) :
    ‖z‖ ≤ Real.sqrt (5 * Q * (v1 ^ 2) ^ K) * M * N * L ^ (-F / 2) := by
  have hs : ‖z‖ ^ 2 ≤ 5 * Q * P * (M * N) ^ 2 * L ^ (-F) := by
    calc
      _ ≤ (5 * M * N / Y) * P * q := hsq
      _ ≤ (5 * M * N / Y) * P * (Q * (Y * M * N) * L ^ (-F)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := AssemblyCert866.block_regroup M N Y P Q (L ^ (-F)) hY.ne'
  have hs' : ‖z‖ ^ 2 ≤ 5 * Q * (v1 ^ 2) ^ K * (M * N) ^ 2 * L ^ (-F) := by
    apply hs.trans
    gcongr
  have hB : (Real.sqrt (5 * Q * (v1 ^ 2) ^ K)) ^ 2 = 5 * Q * (v1 ^ 2) ^ K :=
    Real.sq_sqrt (by positivity)
  have hpow : (L ^ (-F / 2)) ^ 2 = L ^ (-F) := by
    rw [sq, ← Real.rpow_add hL, AssemblyCert866.half_twice]
  apply (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp
  calc
    ‖z‖ ^ 2 ≤ 5 * Q * (v1 ^ 2) ^ K * (M * N) ^ 2 * L ^ (-F) := hs'
    _ = (Real.sqrt (5 * Q * (v1 ^ 2) ^ K) * M * N * L ^ (-F / 2)) ^ 2 := by
      simp only [mul_pow]
      rw [hB, hpow]
      ring

/-- Adapter from the frozen +2 scale count to the unchanged Asm855 sum lemma.
Using K+1/2 yields the exact coefficient 2K+2. -/
theorem sum_bound_two {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N L θ D F cX x : ℝ) (K : ℕ)
    (hB : 0 ≤ B) (hcX : 0 ≤ cX) (hx : 0 ≤ x) (hL : 1 ≤ L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * K * L ^ θ + 2)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * L ^ (-F / 2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * (K : ℝ) + 2) * B * cX) * x * L ^ (-D) := by
  have hcnt : (S.card : ℝ) ≤ 2 * ((K : ℝ) + 1 / 2) * L ^ θ + 1 := by
    nlinarith [Real.one_le_rpow hL hθ0]
  have h := Asm855.sum_bound S T B M N L θ D F ((K : ℝ) + 1 / 2) cX x
    hB (by positivity) hcX hx hL hθ1 hF hcnt hMN hT
  convert h using 1 <;> ring

end EngineAsm.AssemblyHelpers866
