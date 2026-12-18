import AuditClean
import AuditBoxCompose

/-!
Outside audit of Clean, part 2: the four closed LWW stages composed.

* `clean_closed`: lem:clean (C3) with its three named hypotheses `Count.T1`, `Box.B1`, `BoxB3.NormBound`
 supplied by the closed proofs of Dirty and Box.
* `env_abs_le`, `psiComp_bound`, `psiComp_support`: the two kernel facts that Dirty's `DirtyNorm`
 takes as hypotheses (|Ψ^comp| ≤ Cc L^{3A_0}/Y and Ψ^comp ≠ 0 ⇒ |t| ≤ Ct Y), proved for the paper's
 `cmpM1` from C3's own hypotheses with `Cc = 4 η_m² ψ_m` and `Ct = |T_0|` (using the closed piece
 `Clean.CmpBound`, the measure of M₁).
* `moment_final`: the starting inequality of thm:moment (lines 815–817) for the paper's matrix, whose
 hypotheses are only the paper's standing assumptions of line 640 (as in C3) and the representation of
 ψ₁; no matrix input and no kernel fact is left as a hypothesis.
-/

open Reg Count Dirty

namespace AuditCleanCompose

theorem clean_closed (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ)
    (hcmp : k.cmp = cmpM1 L A0 k.Y) (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (hf : 1 ≤ f) (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) (hrep : Clean.PsiRep k.ψ1 g G0 G1) (B : ℕ) :
    IsBound (MB (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) ∅ ∅ B)
      (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
          (1 + L ^ (3 * A0)) * f⁻¹)) :=
  AuditClean.c3 AuditDirty.t1 AuditBox.b1 AuditBox.b3.2.2.2 X k L A0 f v0 ηm ψm T0 G0 G1 g
    hcmp hBand hv0 hV hf hw hη hψ hY hL hA0 hηs hψs hrep B

theorem env_abs_le (k : Kern) (ηm ψm : ℝ) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (z z' : Vec) (Dd a b : ℕ) : |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : (0 : ℝ) ≤ ηm ^ 2 * ψm := mul_nonneg (pow_nonneg hηm 2) hψm
  unfold env
  split_ifs with hdvd hind
  · obtain ⟨h1, h2⟩ := hind
    have hd0 : 0 < k.d0 := by
      by_contra hc
      push_neg at hc
      have : (0 : ℝ) ≤ (Dd : ℝ) := Nat.cast_nonneg _
      linarith
    have hDd : (0 : ℝ) < (Dd : ℝ) := lt_of_lt_of_le hd0 h1
    have hq : |k.d0 / (Dd : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos hd0 hDd)]
      exact (div_le_one hDd).2 h1
    simp only [mul_one, abs_mul]
    have e1 := hη ((a : ℝ) / k.Y)
    have e2 := hη ((b : ℝ) / k.Y)
    have e3 := hψ (((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y)
    have s1 : |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| ≤ 1 * ηm :=
      mul_le_mul hq e1 (abs_nonneg _) zero_le_one
    have s2 : |k.d0 / (Dd : ℝ)| * |k.η ((a : ℝ) / k.Y)| * |k.η ((b : ℝ) / k.Y)| ≤ 1 * ηm * ηm :=
      mul_le_mul s1 e2 (abs_nonneg _) (by linarith)
    have s3 := mul_le_mul s2 e3 (abs_nonneg _) (by nlinarith)
    calc _ ≤ 1 * ηm * ηm * ψm := s3
      _ = ηm ^ 2 * ψm := by ring
  · simp only [mul_zero, zero_mul, abs_zero]
    exact h0
  · simp only [abs_zero]
    exact h0

theorem psiComp_bound (k : Kern) (L A0 ηm ψm : ℝ) (hcmp : k.cmp = cmpM1 L A0 k.Y)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) :
    ∀ (z z' : Vec) (Dd a b : ℕ),
      ‖PsiComp k z z' Dd a b‖ ≤ (4 * ηm ^ 2 * ψm) * L ^ (3 * A0) / k.Y := by
  intro z z' Dd a b
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  unfold PsiComp
  rw [hcmp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc := AuditClean.cmpBound L A0 k.Y (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ)) hL hA0 hY
  have he := env_abs_le k ηm ψm hη hψ z z' Dd a b
  calc |env k z z' Dd a b| * ‖cmpM1 L A0 k.Y (det z z' / (Dd : ℤ) - (b : ℤ) + (a : ℤ))‖
      ≤ (ηm ^ 2 * ψm) * (4 * L ^ (3 * A0) / k.Y) :=
        mul_le_mul he hc (norm_nonneg _) (mul_nonneg (pow_nonneg hηm 2) hψm)
    _ = (4 * ηm ^ 2 * ψm) * L ^ (3 * A0) / k.Y := by ring

theorem psiComp_support (k : Kern) (T0 : ℝ) (hY : 1 ≤ k.Y) (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) :
    ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y := by
  intro z z' Dd a b h
  have hY0 : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have henv : env k z z' Dd a b ≠ 0 := by
    intro h0
    apply h
    simp [PsiComp, h0]
  have hpsi : k.ψ1 (((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y) ≠ 0 := by
    intro h0
    apply henv
    unfold env
    split_ifs <;> simp [h0]
  have hle : |((det z z' / (Dd : ℤ) : ℤ) : ℝ) / k.Y| ≤ T0 := by
    by_contra hc
    push_neg at hc
    exact hpsi (hψs _ hc)
  rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0] at hle
  calc |((det z z' / (Dd : ℤ) : ℤ) : ℝ)| ≤ T0 * k.Y := hle
    _ ≤ |T0| * k.Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0.le

theorem moment_final (X : Data) (k : Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ) (R : ℕ)
    (hcmp : k.cmp = cmpM1 L A0 k.Y) (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i)
    (hf : 1 ≤ f) (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hψs : ∀ x, T0 < |x| → k.ψ1 x = 0) (hrep : Clean.PsiRep k.ψ1 g G0 G1)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1) :
    ‖moment (setup X) (AuditCompose.AAA X k) R‖ ≤
      (Clean.Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹) +
        ((2 ^ X.K) ^ 2 - 1) *
          AuditCompose.Cdirty X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0|
            (BoxB2.CxB2 X.K v0 |T0| (4 * ηm ^ 2 * ψm)) R) ^ (2 * R) :=
  AuditBoxCompose.moment_bound_clean_only X k f v0 ηm ψm L A0 (4 * ηm ^ 2 * ψm) |T0| _ R
    hBand hv0 hV hf hw hη hψ hY (lt_of_lt_of_le zero_lt_one hL) (abs_nonneg _)
    (psiComp_bound k L A0 ηm ψm hcmp hη hψ hY hL hA0) (psiComp_support k T0 hY hψs) hB heps
    (clean_closed X k L A0 f v0 ηm ψm T0 G0 G1 g hcmp hBand hv0 hV hf hw hη hψ hY hL hA0 hηs hψs hrep
      (X.K * R))

end AuditCleanCompose
