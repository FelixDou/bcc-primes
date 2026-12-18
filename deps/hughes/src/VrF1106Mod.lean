import VrF1106Aux

/-!
# VrF1106Mod: proof of `Cof2Vr.VrW1modPt` (n134) from `Cof2VrB.VrFactor` (n136), `Cof2VrB.CZPoly`,
`Cof2VrB.SmoothTail`, `Cof2VrB.EulerEP` (n135)

Cofactor2, Fresh namespace `VrF1106`.
`V_r(W1) = Esum · S_{Z,E}` (VrFactor), `V_r(Wmod w) = cZ(w) · S_{w,E}` (linearity of `Vr`), and the four-term split
`Esum S_{Z,E} - cZ(w) S_{w,E} = (Esum - cZ(Z)) S_{Z,E} + cZ(Z)(S_{Z,E} - S_{Z,∞}) + (cZ(Z) S_{Z,∞} - cZ(w) S_{w,∞})
 + cZ(w)(S_{w,∞} - S_{w,E})`, bounded by RoughABody (at `A + B1 + 2`) with CZPoly, SmoothTail (at `J = A + 2B1 + 3`)
with CZPoly, EulerEP (iii) with `8/w ≤ 8 L^{-A-B1-2}`, and `cZ(w) ≤ cZ(Z)` with SmoothTail;
`‖S_{Z,E}‖ ≤ b + C5 L^{-J}` by EulerEP (i) and SmoothTail.
-/

namespace VrF1106

open Finset Cof2Plan

/-- The four-term estimate, with every quantity abstracted. -/
theorem four_term {E cz cw IZ Iw α C4 C5 CM b g T P1 P2 P3 L2 w : ℝ} {SZ Sw : ℂ}
    (hα : 0 ≤ α) (hC4 : 0 ≤ C4) (hC5 : 0 ≤ C5) (hCM : 0 ≤ CM) (hb : 0 ≤ b) (hg : 1 ≤ g) (hT : 0 ≤ T)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3) (hL2 : 0 ≤ L2)
    (hP1le : P1 ≤ 1) (hP3P2 : P3 ≤ P2) (hL2P3 : L2 * P3 = P2) (hw : 8 / w ≤ 8 * P1)
    (h1 : |IZ| ≤ b) (h3 : |cz * IZ - cw * Iw| ≤ CM * b * g * (8 / w + 2 * T))
    (hTZ : ‖SZ - (IZ : ℂ)‖ ≤ C5 * P3) (hTw : ‖Sw - (Iw : ℂ)‖ ≤ C5 * P3)
    (hcz : cz ≤ C4 * L2) (hcz0 : 0 ≤ cz) (hcw : cw ≤ cz) (hcw0 : 0 ≤ cw)
    (hEb : |E - cz| ≤ α * P1) :
    ‖(E : ℂ) * SZ - (cw : ℂ) * Sw‖ ≤
      (α + α * C5 + 2 * (C4 * C5) + 8 * CM) * (P2 + b * g * (P1 + T)) := by
  have hsplit : (E : ℂ) * SZ - (cw : ℂ) * Sw =
      ((E - cz : ℝ) : ℂ) * SZ + (cz : ℂ) * (SZ - (IZ : ℂ)) + ((cz * IZ - cw * Iw : ℝ) : ℂ) +
        (cw : ℂ) * ((Iw : ℂ) - Sw) := by
    push_cast
    ring
  have hg0 : 0 ≤ g := by linarith
  have hbg : b ≤ b * g := le_mul_of_one_le_right hb hg
  have hbg0 : 0 ≤ b * g := mul_nonneg hb hg0
  have hSZ : ‖SZ‖ ≤ b + C5 * P3 := by
    calc ‖SZ‖ = ‖(SZ - (IZ : ℂ)) + (IZ : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖SZ - (IZ : ℂ)‖ + ‖(IZ : ℂ)‖ := norm_add_le _ _
      _ = ‖SZ - (IZ : ℂ)‖ + |IZ| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C5 * P3 + b := add_le_add hTZ h1
      _ = b + C5 * P3 := by ring
  have hP1P3 : P1 * P3 ≤ P2 := (mul_le_of_le_one_left hP3 hP1le).trans hP3P2
  have t1 : ‖((E - cz : ℝ) : ℂ) * SZ‖ ≤ α * (b * g) * P1 + α * C5 * P2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |E - cz| * ‖SZ‖ ≤ (α * P1) * (b + C5 * P3) :=
          mul_le_mul hEb hSZ (norm_nonneg _) (mul_nonneg hα hP1)
      _ = α * b * P1 + α * C5 * (P1 * P3) := by ring
      _ ≤ α * (b * g) * P1 + α * C5 * P2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbg hα) hP1
          · exact mul_le_mul_of_nonneg_left hP1P3 (mul_nonneg hα hC5)
  have t2 : ‖(cz : ℂ) * (SZ - (IZ : ℂ))‖ ≤ C4 * C5 * P2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcz0]
    calc cz * ‖SZ - (IZ : ℂ)‖ ≤ (C4 * L2) * (C5 * P3) :=
          mul_le_mul hcz hTZ (norm_nonneg _) (mul_nonneg hC4 hL2)
      _ = C4 * C5 * (L2 * P3) := by ring
      _ = C4 * C5 * P2 := by rw [hL2P3]
  have t3 : ‖((cz * IZ - cw * Iw : ℝ) : ℂ)‖ ≤ 8 * CM * (b * g * (P1 + T)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |cz * IZ - cw * Iw| ≤ CM * b * g * (8 / w + 2 * T) := h3
      _ ≤ CM * b * g * (8 * P1 + 8 * T) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hCM hb) hg0)
          linarith
      _ = 8 * CM * (b * g * (P1 + T)) := by ring
  have t4 : ‖(cw : ℂ) * ((Iw : ℂ) - Sw)‖ ≤ C4 * C5 * P2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcw0, norm_sub_rev]
    calc cw * ‖Sw - (Iw : ℂ)‖ ≤ (C4 * L2) * (C5 * P3) :=
          mul_le_mul (hcw.trans hcz) hTw (norm_nonneg _) (mul_nonneg hC4 hL2)
      _ = C4 * C5 * (L2 * P3) := by ring
      _ = C4 * C5 * P2 := by rw [hL2P3]
  rw [hsplit]
  have hsum := norm_add₄_le (a := ((E - cz : ℝ) : ℂ) * SZ) (b := (cz : ℂ) * (SZ - (IZ : ℂ)))
    (c := ((cz * IZ - cw * Iw : ℝ) : ℂ)) (d := (cw : ℂ) * ((Iw : ℂ) - Sw))
  have e1 : 0 ≤ α * P2 := mul_nonneg hα hP2
  have e2 : 0 ≤ α * (b * g * T) := mul_nonneg hα (mul_nonneg hbg0 hT)
  have e3 : 0 ≤ α * C5 * (b * g * (P1 + T)) :=
    mul_nonneg (mul_nonneg hα hC5) (mul_nonneg hbg0 (by linarith))
  have e4 : 0 ≤ C4 * C5 * (b * g * (P1 + T)) :=
    mul_nonneg (mul_nonneg hC4 hC5) (mul_nonneg hbg0 (by linarith))
  have e5 : 0 ≤ CM * P2 := mul_nonneg hCM hP2
  linarith

theorem vrW1modPt (hF : Cof2VrB.VrFactor) (hCZ : Cof2VrB.CZPoly) (hST : Cof2VrB.SmoothTail)
    (hEP : Cof2VrB.EulerEP) : Cof2Vr.VrW1modPt := by
  intro hR κ A fa B1 hκ0 hκ1 hA hfa hB1 ν hν
  have hcA : (0:ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C1, x1, hC1⟩ := hR κ (2 * (fa : ℝ) + 1) (A + B1 + 2) hκ0 hκ1 hcA (by linarith)
  obtain ⟨xF, hxF⟩ := hF
  obtain ⟨C4, x4, hC4nn, hC4⟩ := hCZ hR κ hκ0 hκ1
  obtain ⟨C5, x5, hC5nn, hC5⟩ := hST hR κ (A + 2 * B1 + 3) hκ0 hκ1
  obtain ⟨x6, hx6⟩ := logpow_le_Z (A + B1 + 5) κ hκ1
  have hCMnn : 0 ≤ ∏ p ∈ (M0 fa ν).primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    apply div_nonneg <;> linarith
  have hαnn : 0 ≤ |C1| * (C4 + 1) := mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨|C1| * (C4 + 1) + |C1| * (C4 + 1) * C5 + 2 * (C4 * C5) +
      8 * ∏ p ∈ (M0 fa ν).primeFactors, (p : ℝ) / ((p : ℝ) - 1),
    max (max x1 xF) (max (max x4 x5) (max x6 (Real.exp (((M0 fa ν : ℕ) : ℝ) + 3)))), ?_, ?_⟩
  · have := mul_nonneg hαnn hC5nn
    have := mul_nonneg hC4nn hC5nn
    linarith
  intro x hx w hLw hwZ r hr1 hrL N hN1 hNx
  have hA1 : max x1 xF ≤ x := le_trans (le_max_left _ _) hx
  have hA2 : max (max x4 x5) (max x6 (Real.exp (((M0 fa ν : ℕ) : ℝ) + 3))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hA1
  have hxF' : xF ≤ x := le_trans (le_max_right _ _) hA1
  have hx4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA2
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA2
  have hx6' : x6 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA2
  have hxm : Real.exp (((M0 fa ν : ℕ) : ℝ) + 3) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA2
  have hm0 : (0:ℝ) ≤ ((M0 fa ν : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLm : ((M0 fa ν : ℕ) : ℝ) + 3 ≤ Real.log x := le_log_of_exp_le hxm
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hLL2 : Real.log x ≤ Real.log x ^ (2 * B1) := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (show (1:ℝ) ≤ 2 * B1 by linarith)
    rwa [Real.rpow_one] at this
  have hB12 : Real.log x ^ B1 ≤ Real.log x ^ (2 * B1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hw3 : (3:ℝ) ≤ w := by linarith
  have hwM : ((M0 fa ν : ℕ) : ℝ) ≤ w := by linarith
  have hrw : (r : ℝ) ≤ w := by linarith
  have hwZ' : w ≤ Rough.Zc x κ := hwZ
  have hrZ : (r : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) := by linarith
  have hZpos : 0 < Rough.Zc x κ := Real.exp_pos _
  -- the two factorizations
  have hfac := (hxF x hxF' κ fa ν r N hr1 hrZ hN1).2.1
  have hmod : TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((Wmod x fa ν w y : ℝ) : ℂ)) r N =
      ((Rough.cZ w : ℝ) : ℂ) * TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((muE x fa ν w y : ℝ) : ℂ)) r N :=
    Vr_smul _ (Rough.cZ w) (muE x fa ν w) r N
  rw [hfac, hmod]
  -- the leaves at this point
  have hE := hEP fa ν hfa hν (Rough.Zc x κ) w r N hw3 hwM hwZ' hr1 hrw hN1
  dsimp only at hE
  obtain ⟨hE1, -, hE3⟩ := hE
  have hTZ := hC5 x hx5 fa ν (Rough.Zc x κ) r N (by linarith) (le_refl _)
  have hTw := hC5 x hx5 fa ν w r N (by linarith) hwZ
  have hcz := (hC4 x hx4).1
  have hEs := (hC1 x hx1 N hN1 hNx).2
  -- exponents
  have hP1 : 0 ≤ Real.log x ^ (-A - B1 - 2) := Real.rpow_nonneg hL0.le _
  have hP2 : 0 ≤ Real.log x ^ (-A - 2 * B1 - 1) := Real.rpow_nonneg hL0.le _
  have hP3 : 0 ≤ Real.log x ^ (-(A + 2 * B1 + 3)) := Real.rpow_nonneg hL0.le _
  have hL2 : 0 ≤ Real.log x ^ (2:ℝ) := Real.rpow_nonneg hL0.le _
  have hP1le : Real.log x ^ (-A - B1 - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hP3P2 : Real.log x ^ (-(A + 2 * B1 + 3)) ≤ Real.log x ^ (-A - 2 * B1 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hL2P3 : Real.log x ^ (2:ℝ) * Real.log x ^ (-(A + 2 * B1 + 3)) = Real.log x ^ (-A - 2 * B1 - 1) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hRA : Real.log x ^ (-(A + B1 + 2)) = Real.log x ^ (-A - B1 - 2) := by
    congr 1
    ring
  have hLp : 0 < Real.log x ^ (A + B1 + 2) := Real.rpow_pos_of_pos hL0 _
  have hwge : Real.log x ^ (A + B1 + 2) ≤ w :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A + B1 + 2 ≤ 2 * B1)).trans hLw
  have hw8 : 8 / w ≤ 8 * Real.log x ^ (-A - B1 - 2) := by
    have h1w : 1 / w ≤ 1 / Real.log x ^ (A + B1 + 2) := one_div_le_one_div_of_le hLp hwge
    have e : 1 / Real.log x ^ (A + B1 + 2) = Real.log x ^ (-A - B1 - 2) := by
      rw [one_div, ← Real.rpow_neg hL0.le, show -A - B1 - 2 = -(A + B1 + 2) by ring]
    rw [e] at h1w
    calc 8 / w = 8 * (1 / w) := by ring
      _ ≤ 8 * Real.log x ^ (-A - B1 - 2) := by linarith
  have hLZ : Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ) ≤ C4 * Real.log x ^ (-A - B1 - 2) := by
    have hZb : Real.log x ^ (A + B1 + 5) ≤ Rough.Zc x κ := hx6 x hx6'
    have hLp5 : 0 < Real.log x ^ (A + B1 + 5) := Real.rpow_pos_of_pos hL0 _
    calc Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ)
        ≤ Real.log x / Rough.Zc x κ * (C4 * Real.log x ^ (2:ℝ)) :=
          mul_le_mul_of_nonneg_left hcz (div_nonneg hL0.le hZpos.le)
      _ = C4 * (Real.log x ^ (2:ℝ) * Real.log x / Rough.Zc x κ) := by ring
      _ = C4 * (Real.log x ^ ((2:ℝ) + 1) / Rough.Zc x κ) := by rw [Real.rpow_add_one hL0.ne']
      _ ≤ C4 * (Real.log x ^ ((2:ℝ) + 1) / Real.log x ^ (A + B1 + 5)) := by
          apply mul_le_mul_of_nonneg_left _ hC4nn
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL0.le _) hLp5 hZb
      _ = C4 * Real.log x ^ (-A - B1 - 2) := by
          rw [← Real.rpow_sub hL0]
          congr 2
          ring
  have hEb : |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
      |C1| * (C4 + 1) * Real.log x ^ (-A - B1 - 2) := by
    have hnn : 0 ≤ Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ) :=
      mul_nonneg (div_nonneg hL0.le hZpos.le) (cZ_nonneg _)
    calc |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)|
        ≤ C1 * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
            C1 * Real.log x ^ (-(A + B1 + 2)) := hEs
      _ = C1 * (Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ)) +
            C1 * Real.log x ^ (-A - B1 - 2) := by rw [hRA]; ring
      _ ≤ |C1| * (Real.log x / Rough.Zc x κ * Rough.cZ (Rough.Zc x κ)) +
            |C1| * Real.log x ^ (-A - B1 - 2) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hnn)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hP1)
      _ ≤ |C1| * (C4 * Real.log x ^ (-A - B1 - 2)) + |C1| * Real.log x ^ (-A - B1 - 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hLZ (abs_nonneg _)) le_rfl
      _ = |C1| * (C4 + 1) * Real.log x ^ (-A - B1 - 2) := by ring
  exact four_term hαnn hC4nn hC5nn hCMnn (b_nonneg r) (g_one_le N) (T_nonneg w N)
    hP1 hP2 hP3 hL2 hP1le hP3P2 hL2P3 hw8 hE1 hE3 hTZ hTw hcz (cZ_nonneg _) (cZ_mono hwZ')
    (cZ_nonneg w) hEb

end VrF1106
