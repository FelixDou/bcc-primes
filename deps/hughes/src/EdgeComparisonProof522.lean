import RootEdgeEdgeComparison487
import RootEdgeArithmeticExpansion487
import RootEdgeModelIntegralFormula487
import RootEdgeRegionCount487
import RootEdgeEnvelopes487
import RootEdgeErrorAbsorption487

/-! unit: n122 `RootEdge487.EdgeComparison` from n109 `ArithmeticExpansion`,
n106 `ModelIntegralFormula`, n113 `RegionCount`, n119 `Envelopes` and n120 `ErrorAbsorption`
(paper line 1000).

For `x` past both thresholds, the arithmetic mass is `C^2 Σ_p w_p N_p` (n109) and the model
integral is `C^2 Σ_p w_p dens_p vol_p` (n106), over the same keys with `T = size F k`.
So the difference is `C^2 Σ_p w_p (N_p - S dens_p vol_p)`, `S = AB/(π²/6)`. Each bracket is at
most `AB · Err` by n113 with the envelopes of n119 (`modulus ≤ exp(3α L^u)`, hence
`modulus^4 ≤ exp(12α L^u)`, and `boundary ≤ exp(CB L^u)`), and `C^2 Σ_p w_p ≤ exp(CM L^u)`
by n119. Then n120 at n113's `C0` bounds `exp(CM L^u) · Err` by `x^(-1/4000)`. -/

namespace EdgeComparisonProof522
open RootEdge487 MeasureTheory

/-- The weighted per-key summation, over an arbitrary finite index set. -/
theorem sum_bound {ι : Type*} (s : Finset ι) (Cc S M E : ℝ) (w a d v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hE : 0 ≤ E)
    (hab : ∀ i ∈ s, |a i - S * d i * v i| ≤ E)
    (hM : Cc ^ 2 * ∑ i ∈ s, w i ≤ M) :
    |Cc ^ 2 * ∑ i ∈ s, w i * a i - S * (Cc ^ 2 * ∑ i ∈ s, w i * d i * v i)| ≤ M * E := by
  have h1 : Cc ^ 2 * ∑ i ∈ s, w i * a i - S * (Cc ^ 2 * ∑ i ∈ s, w i * d i * v i)
      = Cc ^ 2 * ∑ i ∈ s, w i * (a i - S * d i * v i) := by
    have e1 : Cc ^ 2 * ∑ i ∈ s, w i * a i = ∑ i ∈ s, Cc ^ 2 * (w i * a i) :=
      Finset.mul_sum _ _ _
    have e2 : S * (Cc ^ 2 * ∑ i ∈ s, w i * d i * v i) =
        ∑ i ∈ s, S * (Cc ^ 2 * (w i * d i * v i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e3 : Cc ^ 2 * ∑ i ∈ s, w i * (a i - S * d i * v i) =
        ∑ i ∈ s, Cc ^ 2 * (w i * (a i - S * d i * v i)) :=
      Finset.mul_sum _ _ _
    rw [e1, e2, e3, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1]
  have hC : 0 ≤ Cc ^ 2 := sq_nonneg _
  calc |Cc ^ 2 * ∑ i ∈ s, w i * (a i - S * d i * v i)|
      = Cc ^ 2 * |∑ i ∈ s, w i * (a i - S * d i * v i)| := by
        rw [abs_mul, abs_of_nonneg hC]
    _ ≤ Cc ^ 2 * ∑ i ∈ s, |w i * (a i - S * d i * v i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hC
    _ ≤ Cc ^ 2 * ∑ i ∈ s, w i * E := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)
    _ = (Cc ^ 2 * ∑ i ∈ s, w i) * E := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ M * E := mul_le_mul_of_nonneg_right hM hE

/-- `x^(1/6) = exp(log x / 6)` for `x > 0`. -/
theorem rpow_sixth (x : ℝ) (hx : 0 < x) : x ^ (1 / 6 : ℝ) = Real.exp (Real.log x / 6) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- `m ≤ exp(3αt)` with `0 ≤ m` gives `m^4 ≤ exp(12αt)`. -/
theorem pow_four_le (m t : ℝ) (hm0 : 0 ≤ m) (hm : m ≤ Real.exp (3 * alpha * t)) :
    m ^ 4 ≤ Real.exp (12 * alpha * t) := by
  have h : Real.exp (12 * alpha * t) = Real.exp (3 * alpha * t) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]
  exact pow_le_pow_left₀ hm0 hm 4

theorem edgeComparison (hAE : RootEdge487.ArithmeticExpansion)
    (hMI : RootEdge487.ModelIntegralFormula) (hRC : RootEdge487.RegionCount)
    (hEnv : RootEdge487.Envelopes) (hEA : RootEdge487.ErrorAbsorption) :
    RootEdge487.EdgeComparison := by
  intro F hF
  obtain ⟨C0, hC0, HRC⟩ := hRC
  obtain ⟨xE, hxE, HE⟩ := hEnv F hF
  obtain ⟨xA, _hxA, HA⟩ := hEA F hF C0 hC0
  refine ⟨max xE xA, le_trans hxE (le_max_left _ _), ?_⟩
  intro x hx X hX k A B hAt hact comp rev
  have hxE' : xE ≤ x := le_trans (le_max_left _ _) hx
  have hxA' : xA ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hlog, hA2, hB2, hT1, hvT, hBand, hcw, hprimes, hPB, hmod, hbdry, hmass⟩ :=
    HE x hxE' X hX k A B hAt hact
  obtain ⟨hRH, hxA6, hxB6⟩ := hAt
  have hY : 1 ≤ k.Y := hRH.1.2.2.2.2.1
  have hcmp : k.cmp = Dirty.cmpM1 (Real.log x) F.A0 k.Y := hRH.2.2.2.1
  have hν : F.ν ≠ 0 := hF.1
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hexpA : Real.exp (Real.log x / 6) ≤ A := by rw [← rpow_sixth x hx0]; exact hxA6
  have hexpB : Real.exp (Real.log x / 6) ≤ B := by rw [← rpow_sixth x hx0]; exact hxB6
  have hvT' : |(F.ν : ℝ)| * size F k ≤ A * B / 2 := hvT
  -- n109 and n106 at `L = log x`, `T = size F k`.
  have hAEq := hAE X k (Real.log x) F.A0 F.ν A B (size F k) hν hA0 hB0 hT1 hBand
    (fun i p hp => (hprimes i p hp).2) hcmp hPB comp rev
  have hMIq := (hMI X k F.ν A B (size F k) comp rev).2.2
  rw [hAEq, hMIq]
  -- The per-key error, uniform over the keys.
  have hErr0 : 0 ≤ 64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
      Real.exp (-(Real.log x) / 1200) +
      Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600) := by
    have h64 : 0 ≤ 64 * C0 := by linarith
    exact add_nonneg (mul_nonneg (mul_nonneg h64 (Real.exp_pos _).le) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hAB : 0 ≤ A * B := mul_nonneg hA0.le hB0.le
  have hkey : ∀ p ∈ keys X F.ν (size F k),
      |(count X k F.ν A B p : ℝ) -
        A * B / (Real.pi ^ 2 / 6) * density X p * (volume (region X k F.ν A B p)).toReal| ≤
      A * B * (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
        Real.exp (-(Real.log x) / 1200) +
        Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)) := by
    intro p hp
    refine le_trans (HRC X k F.ν F.c (Real.log x) A B (size F k) p hν hA2 hB2 hT1 hlog
      hexpA hexpB hvT' hBand hcw hprimes hY hp) ?_
    apply mul_le_mul_of_nonneg_left _ hAB
    have hm4 : (modulus X p : ℝ) ^ 4 ≤ Real.exp (12 * alpha * Real.log x ^ u F) :=
      pow_four_le _ _ (Nat.cast_nonneg _) (hmod p hp)
    have hC0' : 0 ≤ 64 * C0 := by linarith
    have h1 : 64 * C0 * (modulus X p : ℝ) ^ 4 * Real.exp (-(Real.log x) / 1200) ≤
        64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
          Real.exp (-(Real.log x) / 1200) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm4 hC0') (Real.exp_pos _).le
    have h2 : boundary X k F.ν F.c (size F k) * Real.exp (-(Real.log x) / 3600) ≤
        Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600) :=
      mul_le_mul_of_nonneg_right hbdry (Real.exp_pos _).le
    exact add_le_add h1 h2
  have hS := sum_bound (keys X F.ν (size F k)) (Reg.C (Dirty.setup X))
    (A * B / (Real.pi ^ 2 / 6)) (Real.exp (CM F * Real.log x ^ u F))
    (A * B * (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
        Real.exp (-(Real.log x) / 1200) +
        Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)))
    (weight X k comp rev) (fun p => (count X k F.ν A B p : ℝ)) (density X)
    (fun p => (volume (region X k F.ν A B p)).toReal)
    (fun p _ => norm_nonneg _) (mul_nonneg hAB hErr0) hkey (hmass comp rev)
  refine le_trans hS ?_
  have hfin := HA x hxA'
  calc Real.exp (CM F * Real.log x ^ u F) *
        (A * B * (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
          Real.exp (-(Real.log x) / 1200) +
          Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600)))
      = A * B * (Real.exp (CM F * Real.log x ^ u F) *
          (64 * C0 * Real.exp (12 * alpha * Real.log x ^ u F) *
            Real.exp (-(Real.log x) / 1200) +
            Real.exp (CB F * Real.log x ^ u F) * Real.exp (-(Real.log x) / 3600))) := by
        ring
    _ ≤ A * B * x ^ (-(1 / 4000 : ℝ)) := mul_le_mul_of_nonneg_left hfin hAB

end EdgeComparisonProof522
