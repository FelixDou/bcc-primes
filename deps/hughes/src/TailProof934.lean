import RoughPlan
import TailCertificates934

namespace TailProof934

open Finset

lemma log_lower {Z : ℝ} (hZ : Real.exp 2 ≤ Z) : 2 ≤ Real.log Z := by
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 2).trans_le hZ)).2 hZ

lemma tail_subset (U : ℝ) :
    Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊ ⊆ Icc 1 ⌊U⌋₊ := by
  intro v hv
  obtain ⟨hv1, hv2⟩ := mem_Icc.mp hv
  exact mem_Icc.mpr ⟨by omega, hv2⟩

lemma rankin_factor {Z U : ℝ} (hZ : Real.exp 2 ≤ Z) (hU : 1 ≤ U)
    {v : ℕ} (hv : v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊) :
    1 ≤ U ^ (-(1 / (4 * Real.log Z))) * (v : ℝ) ^ (1 / (2 * Real.log Z)) := by
  have hU0 : 0 < U := by linarith
  have hlog := log_lower hZ
  have hs : 0 ≤ 1 / (2 * Real.log Z) := by positivity
  have hvcast : (⌊U ^ (1 / 2 : ℝ)⌋₊ : ℝ) + 1 ≤ (v : ℝ) := by
    exact_mod_cast (mem_Icc.mp hv).1
  have hvroot : U ^ (1 / 2 : ℝ) ≤ (v : ℝ) :=
    ((Nat.lt_floor_add_one (U ^ (1 / 2 : ℝ))).trans_le hvcast).le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hU0.le _) hvroot hs
  rw [← Real.rpow_mul hU0.le, TailCert934.exponent] at hpow
  have hpos : 0 ≤ U ^ (-(1 / (4 * Real.log Z))) := Real.rpow_nonneg hU0.le _
  have hid : U ^ (-(1 / (4 * Real.log Z))) * U ^ (1 / (4 * Real.log Z)) = 1 := by
    rw [Real.rpow_neg hU0.le, inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hU0 _))]
  calc
    1 = U ^ (-(1 / (4 * Real.log Z))) * U ^ (1 / (4 * Real.log Z)) := hid.symm
    _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (v : ℝ) ^ (1 / (2 * Real.log Z)) :=
      mul_le_mul_of_nonneg_left hpow hpos

/-- Rankin for a finite tail, with an arbitrary nonnegative envelope. -/
lemma rankin_sum {Z U : ℝ} (hZ : Real.exp 2 ≤ Z) (hU : 1 ≤ U)
    (a f w : ℕ → ℝ)
    (hw : ∀ v ∈ Icc 1 ⌊U⌋₊, 0 ≤ w v)
    (hf : ∀ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, |f v| ≤ w v) :
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, a v * f v| ≤
      U ^ (-(1 / (4 * Real.log Z))) *
        ∑ v ∈ Icc 1 ⌊U⌋₊, |a v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * w v := by
  have hU0 : 0 ≤ U := by linarith
  have hfac : 0 ≤ U ^ (-(1 / (4 * Real.log Z))) := Real.rpow_nonneg hU0 _
  calc
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, a v * f v| ≤
        ∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, |a v * f v| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊,
        U ^ (-(1 / (4 * Real.log Z))) *
          (|a v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * w v) := by
      apply sum_le_sum
      intro v hv
      have hwv := hw v (tail_subset U hv)
      calc
        |a v * f v| = |a v| * |f v| := abs_mul _ _
        _ ≤ |a v| * w v := mul_le_mul_of_nonneg_left (hf v hv) (abs_nonneg _)
        _ ≤ (|a v| * w v) *
              (U ^ (-(1 / (4 * Real.log Z))) * (v : ℝ) ^ (1 / (2 * Real.log Z))) :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hwv) (rankin_factor hZ hU hv)
        _ = _ := by ring
    _ = U ^ (-(1 / (4 * Real.log Z))) *
        ∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊,
          |a v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * w v := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hfac
      apply sum_le_sum_of_subset_of_nonneg (tail_subset U)
      intro v hv _
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (hw v hv)

lemma inner_expand (t l : ℝ) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + l) / (n : ℝ)) =
      (∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)) +
        l * ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- Both frozen tail bounds, with exactly the three planned graph premises. -/
theorem main (hMass : RoughPlan.UMass) (hMu : RoughPlan.MuElem)
    (hLog : RoughPlan.LogBound) : RoughPlan.Tail := by
  intro hPNT
  obtain ⟨M, hM⟩ := hMass
  obtain ⟨B, hB⟩ := hLog hPNT
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let K : ℝ := max M 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hMK : M ≤ K := le_max_left _ _
  have hKC : K ≤ K * (B + 1) := le_mul_of_one_le_right hK0 (by linarith)
  have hMC : M ≤ K * (B + 1) := hMK.trans hKC
  refine ⟨K * (B + 1), ?_⟩
  intro Z U hZ hU N hN hNZ
  have hz2 := log_lower hZ
  have hz0 : 0 ≤ Real.log Z := by linarith
  have hU0 : 0 ≤ U := by linarith
  have ha0 : 0 ≤ U ^ (-(1 / (4 * Real.log Z))) := Real.rpow_nonneg hU0 _
  have hMom := hM Z hZ N hN hNZ ⌊U⌋₊
  have hMom0 : (∑ v ∈ Icc 1 ⌊U⌋₊,
      |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))) ≤ K * Real.log Z :=
    hMom.1.trans (mul_le_mul_of_nonneg_right hMK hz0)
  have hMom1 : (∑ v ∈ Icc 1 ⌊U⌋₊,
      |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v) ≤
        K * Real.log Z ^ 2 :=
    hMom.2.trans (mul_le_mul_of_nonneg_right hMK (sq_nonneg _))
  have hvlog : ∀ v ∈ Icc 1 ⌊U⌋₊, 0 ≤ Real.log (v : ℝ) := by
    intro v hv
    apply Real.log_nonneg
    exact_mod_cast (mem_Icc.mp hv).1
  constructor
  · have hd := rankin_sum hZ hU (RoughPlan.u Z N)
      (fun v => ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ))
      (fun _ => 1) (by intro v hv; norm_num) (by intro v hv; exact hMu _)
    simp only [mul_one] at hd
    calc
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) *
          ∑ v ∈ Icc 1 ⌊U⌋₊, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) := hd
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (K * Real.log Z) :=
        mul_le_mul_of_nonneg_left hMom0 ha0
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (K * (B + 1) * Real.log Z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKC hz0) ha0
      _ = _ := by ring
  · have he := rankin_sum hZ hU (RoughPlan.u Z N)
      (fun v => ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ))
      (fun v => B + Real.log v)
      (by intro v hv; exact add_nonneg hB0 (hvlog v hv)) (by
        intro v hv
        rw [inner_expand]
        calc
          _ ≤ |∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| +
              |Real.log (v : ℝ) * ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| := abs_add_le _ _
          _ ≤ B + Real.log v := by
            rw [abs_mul, abs_of_nonneg (hvlog v (tail_subset U hv))]
            exact add_le_add (hB _) (by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (hMu (U / (v : ℝ))) (hvlog v (tail_subset U hv))))
    have hsplit : (∑ v ∈ Icc 1 ⌊U⌋₊,
        |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * (B + Real.log v)) =
        B * (∑ v ∈ Icc 1 ⌊U⌋₊, |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))) +
          ∑ v ∈ Icc 1 ⌊U⌋₊,
            |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro v hv
      ring
    calc
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) *
          ∑ v ∈ Icc 1 ⌊U⌋₊,
            |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * (B + Real.log v) := he
      _ = U ^ (-(1 / (4 * Real.log Z))) *
          (B * (∑ v ∈ Icc 1 ⌊U⌋₊,
            |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z))) +
            ∑ v ∈ Icc 1 ⌊U⌋₊,
              |RoughPlan.u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v) := by rw [hsplit]
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) *
          (B * (K * Real.log Z) + K * Real.log Z ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hMom0 hB0) hMom1) ha0
      _ ≤ U ^ (-(1 / (4 * Real.log Z))) * (K * (B + 1) * Real.log Z ^ 2) :=
        mul_le_mul_of_nonneg_left (TailCert934.absorption hK0 hB0 (by linarith)) ha0
      _ = _ := by ring


end TailProof934
