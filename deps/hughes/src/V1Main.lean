import MertensV1
import V1Chain

/-!
unit prototype (proof module, node n18), module 4: the band and the bound. Retargeted on
unit to import the frozen `MertensV1` (node n24) and prove `MertensV1.V1Bound` directly;
the local draft `V1DraftDefs` is no longer used. No other change to the proof.

For real `c ≥ 2` and `w ≥ 16`, with `A = ⌊e^w⌋₊` and `K = ⌊w / log 4⌋₊`:
* the band Finset is `(Ioc A ⌊e^{cw}⌋₊).filter Prime`;
* `A 4^K ≤ e^{2w} ≤ e^{cw}`, so the band contains `(A, A 4^K]`;
* `chain` with `L = 2w` gives `Vsum c w ≥ K (log 2 / 4) / (2w) ≥ 1/16 - log 2 / (8w) ≥ 1/32`.
So V1 holds with `v0 = 1/32` and `W0 = 16`, uniformly in `c ≥ 2`.
-/

namespace V1Proto

open Real

/-- The binding band Finset is the set of primes in `(⌊e^w⌋₊, ⌊e^{cw}⌋₊]` (any real `c`, `w`). -/
lemma band_eq (c w : ℝ) :
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
      (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
    Nat.floor_lt (Real.exp_pos w).le]
  tauto

lemma exp16 : (3794948 : ℝ) ≤ Real.exp 16 := by
  have h := Real.exp_one_gt_d9
  have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  have : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : (3794948 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
  linarith

/-- V1 at every `c ≥ 2`, explicit constants: for `w ≥ 16`, `1/32 ≤ Vsum c w`. -/
theorem v1_explicit (c : ℝ) (hc : 2 ≤ c) (w : ℝ) (hw : 16 ≤ w) :
    (1 : ℝ) / 32 ≤ Band.Vsum c w := by
  rw [Band.Vsum, band_eq c w]
  set A := ⌊Real.exp w⌋₊ with hAdef
  set B := ⌊Real.exp (c * w)⌋₊ with hBdef
  set K := ⌊w / Real.log 4⌋₊ with hKdef
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hexpw : (3794948 : ℝ) ≤ Real.exp w :=
    exp16.trans (Real.exp_le_exp.mpr hw)
  have hA : 3794948 ≤ A := Nat.le_floor (by exact_mod_cast hexpw)
  have hAreal : (A : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hA1 : (1 : ℝ) ≤ A := by
    have : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) * Real.log 4 ≤ w := by
    have := Nat.floor_le (div_nonneg hw0 hlog4.le)
    rw [← hKdef] at this
    rwa [le_div_iff₀ hlog4] at this
  have hKgt : w / Real.log 4 < K + 1 := by
    have := Nat.lt_floor_add_one (w / Real.log 4)
    rwa [← hKdef] at this
  have h4K : (4 : ℝ) ^ K ≤ Real.exp w := by
    have : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr hKle
  have hprod : (A : ℝ) * 4 ^ K ≤ Real.exp (2 * w) := by
    calc (A : ℝ) * 4 ^ K ≤ Real.exp w * Real.exp w :=
          mul_le_mul hAreal h4K (by positivity) (Real.exp_pos w).le
      _ = Real.exp (2 * w) := by rw [← Real.exp_add]; ring_nf
  have hprodc : (A : ℝ) * 4 ^ K ≤ Real.exp (c * w) :=
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnat : A * 4 ^ K ≤ B := Nat.le_floor (by push_cast; exact hprodc)
  have hlogL : Real.log ((A : ℝ) * 4 ^ K) ≤ 2 * w := by
    calc Real.log ((A : ℝ) * 4 ^ K) ≤ Real.log (Real.exp (2 * w)) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * w := Real.log_exp _
  have hchain := chain A K hA (2 * w) hlogL
  have hmono : S A (A * 4 ^ K) ≤ S A B :=
    S_mono_right (Nat.le_mul_of_pos_right A (by positivity)) hnat
  -- arithmetic: K (log 2 / 4) / (2w) ≥ 1/32
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
  -- from hKgt: w < (K + 1) * log 4 = 2 (K + 1) log 2
  have hK2 : w < (K + 1) * (2 * Real.log 2) := by
    rw [div_lt_iff₀ hlog4, hl4] at hKgt
    linarith
  have hfinal : (1 : ℝ) / 32 ≤ (K : ℝ) * (Real.log 2 / 4 / (2 * w)) := by
    have hw' : 0 < w := by linarith
    rw [show (K : ℝ) * (Real.log 2 / 4 / (2 * w)) = (K * Real.log 2) / (8 * w) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    -- 8w/32 = w/4 ≤ K log 2, from w < 2 (K+1) log 2 and w ≥ 16 > 4 log 2
    nlinarith
  show (1 : ℝ) / 32 ≤ S A B
  linarith

/-- The frozen bound `MertensV1.V1Bound` (node n24), with `v0 = 1/32` and `W0 = 16`. -/
theorem v1 : MertensV1.V1Bound := by
  intro c hc
  exact ⟨1 / 32, 16, by norm_num, fun w hw => v1_explicit c hc w hw⟩

end V1Proto
