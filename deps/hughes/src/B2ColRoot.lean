import B2Pieces

/-!
`BoxB2.B2Col` (n23) from its three frozen pieces in `B2Pieces.lean`:
`CountLine` (piece a), `WeightBound` (piece b) and `ColReduce` (piece c). Real arithmetic only:
`H = Cc L^{3A0}/Y`, `T = Ct Y`, `N0 = 8 (Ct+16)² Y (f⁻¹ + Y^{-0.1})`; the count bound of piece (a) is at
most `N0` for primes `p ≥ f ≥ 1` (`bridge`), and `H · N0 · B^K max(1,v0⁻¹)^K` is `8/64` of the frozen bound.
-/

namespace B2Pieces
namespace ColRoot

open Reg Count Dirty BoxB2

/-- `8R²Y/p + 2RY^{0.8} + 1 ≤ 8R²Y(f⁻¹ + Y^{-0.1})` for `R = Ct+16`, `Ct ≥ 0`, `Y ≥ 1`, `1 ≤ f ≤ p`. -/
theorem bridge (Ct Y f : ℝ) (p : ℕ) (hCt : 0 ≤ Ct) (hY : 1 ≤ Y) (hf : 1 ≤ f) (hfp : f ≤ p) :
    8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 ≤
      8 * (Ct + 16) ^ 2 * Y * (f⁻¹ + Y ^ (-(0.1 : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hf0 : 0 < f := by linarith
  have h89 : Y ^ (0.8 : ℝ) ≤ Y ^ (0.9 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have h19 : (1 : ℝ) ≤ Y ^ (0.9 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hYY : Y * Y ^ (-(0.1 : ℝ)) = Y ^ (0.9 : ℝ) := by
    rw [show (0.9 : ℝ) = 1 + (-(0.1 : ℝ)) by norm_num, Real.rpow_add hY0, Real.rpow_one]
  have hpf : Y / p ≤ Y / f := div_le_div_of_nonneg_left hY0.le hf0 hfp
  have hR : (0 : ℝ) ≤ 8 * (Ct + 16) ^ 2 := by positivity
  have h1 : 8 * (Ct + 16) ^ 2 * Y / p ≤ 8 * (Ct + 16) ^ 2 * Y * f⁻¹ := by
    rw [mul_div_assoc, mul_assoc (8 * (Ct + 16) ^ 2), ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpf hR
  have hA : 2 * (Ct + 16) * Y ^ (0.8 : ℝ) ≤ 2 * (Ct + 16) * Y ^ (0.9 : ℝ) :=
    mul_le_mul_of_nonneg_left h89 (by linarith)
  have hB : (0 : ℝ) ≤ (8 * (Ct + 16) ^ 2 - 2 * (Ct + 16) - 1) * Y ^ (0.9 : ℝ) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h2 : 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1 ≤ 8 * (Ct + 16) ^ 2 * Y ^ (0.9 : ℝ) := by
    nlinarith
  calc 8 * (Ct + 16) ^ 2 * Y / p + 2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1
      = 8 * (Ct + 16) ^ 2 * Y / p + (2 * (Ct + 16) * Y ^ (0.8 : ℝ) + 1) := by ring
    _ ≤ 8 * (Ct + 16) ^ 2 * Y * f⁻¹ + 8 * (Ct + 16) ^ 2 * Y ^ (0.9 : ℝ) := add_le_add h1 h2
    _ = 8 * (Ct + 16) ^ 2 * Y * (f⁻¹ + Y ^ (-(0.1 : ℝ))) := by rw [← hYY]; ring

/-- B2Col from the three pieces. -/
theorem b2Col (ha : CountLine) (hb : WeightBound) (hc : ColReduce) : B2Col := by
  intro X k f v0 L A0 Cc Ct good hBand hv0 hV hf hw hgood hY hCt hnorm hsupp B St I hI t
  have hY0 : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have hH : 0 ≤ Cc * L ^ (3 * A0) / k.Y :=
    (norm_nonneg (PsiComp k e1 e1 1 1 1)).trans (hnorm e1 e1 1 1 1)
  have hC : 0 ≤ Cc * L ^ (3 * A0) := by
    have h := (le_div_iff₀ hY0).mp hH
    simpa using h
  have hfac : 0 ≤ f⁻¹ + k.Y ^ (-(0.1 : ℝ)) := by
    have h1 : 0 < k.Y ^ (-(0.1 : ℝ)) := Real.rpow_pos_of_pos hY0 _
    have h2 : 0 ≤ f⁻¹ := inv_nonneg.mpr (by linarith)
    linarith
  have hN0 : 0 ≤ 8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by positivity
  have hcount : ∀ (zs : X.Zz.Pos) (Dd p : ℕ) (lam : Option (ZMod p)),
      1 ≤ Dd → p.Prime → ¬ p ∣ Dd → f ≤ p →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
        k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
      (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
          |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ Ct * k.Y ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤
        8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
    intro zs Dd p lam hD hp hpD hfp hcl
    exact (ha X zs Dd p k.Y Ct lam hD hY hCt hp hpD hcl).trans (bridge Ct k.Y f p hCt hY hf hfp)
  have h1 := hc X k good f (Cc * L ^ (3 * A0) / k.Y) (Ct * k.Y)
    (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) hBand hw hgood hN0 hnorm hsupp
    hcount B St I hI t
  have h2 := hb X v0 B I (exc t.1) t.1.1.1 hv0 hV t.2 hI
  have hfinal : ∀ W : ℝ, W ≤ (B : ℝ) ^ X.K * (max 1 v0⁻¹) ^ X.K →
      Cc * L ^ (3 * A0) / k.Y * (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) * W ≤
        CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
    intro W hW
    have hP : 0 ≤ (Cc * L ^ (3 * A0)) * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ X.K * (B : ℝ) ^ X.K *
        (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
      have hm : 0 ≤ max 1 v0⁻¹ := le_trans zero_le_one (le_max_left _ _)
      have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg (Ct + 16)))
        (pow_nonneg hm X.K)) (pow_nonneg hB0 X.K)) hfac
      exact this
    calc Cc * L ^ (3 * A0) / k.Y * (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) * W
        ≤ Cc * L ^ (3 * A0) / k.Y * (8 * (Ct + 16) ^ 2 * k.Y * (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) *
            ((B : ℝ) ^ X.K * (max 1 v0⁻¹) ^ X.K) :=
          mul_le_mul_of_nonneg_left hW (mul_nonneg hH hN0)
      _ = 8 * ((Cc * L ^ (3 * A0)) * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ X.K * (B : ℝ) ^ X.K *
            (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) := by
          field_simp
      _ ≤ 64 * ((Cc * L ^ (3 * A0)) * (Ct + 16) ^ 2 * (max 1 v0⁻¹) ^ X.K * (B : ℝ) ^ X.K *
            (f⁻¹ + k.Y ^ (-(0.1 : ℝ)))) := by linarith
      _ = CxB2 X.K v0 Ct Cc * (B : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))) := by
          unfold CxB2
          ring
  exact h1.trans (hfinal _ h2)

end ColRoot
end B2Pieces
