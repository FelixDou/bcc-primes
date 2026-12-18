import TypeIPlan

namespace Price890

open Finset

/-- The precise arithmetic kernel intended for TotientLog. This definition
is local pricing material, not a new frozen stage definition. -/
noncomputable def totientKernel (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) ^ (2 : ℕ) /
    ((n : ℝ) * (n.totient : ℝ))

/-- Finite arithmetic identity used by the analytic bridge; proved in TotientIdentity890. -/
def TotientConvolution : Prop :=
  ∀ Q : ℕ, ∑ j ∈ range Q, 1 / ((j + 1).totient : ℝ) =
    ∑ d ∈ Icc 1 Q, totientKernel d * (harmonic (Q / d) : ℝ)

/-- Analytic reduction with its arithmetic hypotheses exposed. TotientIdentity890
instantiates both hypotheses and proves the closed frozen target. -/
theorem totientLog_of_convolution (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a)
    (hconv : ∀ Q : ℕ, ∑ j ∈ range Q, 1 / ((j + 1).totient : ℝ) =
      ∑ d ∈ Icc 1 Q, a d * (harmonic (Q / d) : ℝ)) : TypeIPlan.TotientLog := by
  refine ⟨1 + ∑' n, a n, ?_, ?_⟩
  · have hts : 0 ≤ ∑' n, a n := tsum_nonneg ha
    linarith
  · intro Q
    rw [hconv]
    have hlog : 0 ≤ 1 + Real.log ((Q : ℝ) + 1) := by
      have : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by
        have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
        linarith)
      linarith
    have hh : ∀ d : ℕ, (harmonic (Q / d) : ℝ) ≤ 1 + Real.log ((Q : ℝ) + 1) := by
      intro d
      have hm : harmonic (Q / d) ≤ harmonic (Q + 1) := by
        unfold harmonic
        apply sum_le_sum_of_subset_of_nonneg (range_mono
          ((Nat.div_le_self Q d).trans (Nat.le_succ Q)))
        intro n hn hn'
        positivity
      have hm' : (harmonic (Q / d) : ℝ) ≤ (harmonic (Q + 1) : ℝ) := by exact_mod_cast hm
      exact hm'.trans (by simpa using harmonic_le_one_add_log (Q + 1))
    calc
      _ ≤ ∑ d ∈ Icc 1 Q, a d * (1 + Real.log ((Q : ℝ) + 1)) := by
        exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hh d) (ha d))
      _ = (∑ d ∈ Icc 1 Q, a d) * (1 + Real.log ((Q : ℝ) + 1)) := by rw [sum_mul]
      _ ≤ (1 + ∑' n, a n) * (1 + Real.log ((Q : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hlog
        have hsum : ∑ d ∈ Icc 1 Q, a d ≤ ∑' n, a n :=
          hs.sum_le_tsum (Icc 1 Q) (fun n hn => ha n)
        linarith

lemma totientKernel_nonneg (n : ℕ) : 0 ≤ totientKernel n := by
  unfold totientKernel
  positivity

theorem totientLog_of_summable_convolution (hconv : TotientConvolution)
    (hs : Summable totientKernel) : TypeIPlan.TotientLog :=
  totientLog_of_convolution totientKernel totientKernel_nonneg hs hconv

end Price890
