import NormScalar279
import DirtyT3

namespace Dirty.Norm279
open Reg Matrix

/-- Uses exactly the seven frozen pieces, in the order supplied to the gate. -/
theorem dirtyNorm (hs : Dirty.Schur) (hF0 : Dirty.RawF0) (hBk0 : Dirty.RawBk0)
    (hF1 : Dirty.RawF1) (hBk1 : Dirty.RawBk1)
    (hC0 : Dirty.CompF0) (hCB0 : Dirty.CompBk0) : Dirty.DirtyNorm := by
  intro X k f v0 ηm ψm L A0 Cc Ct Cx good hBand hv0 hV hf hw hη hψ hg
    hY hL hCt hCx hcomp hsupport B hB heps hCF hCB St I hdirty
  change Finset (Fin (setup X).K) at St I
  let e : ℝ := (B : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
    (B : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))
  let T : ℝ := (X.K : ℝ) + 1
  let c0 : ℝ := 16 * ηm ^ 2 * ψm
  let c1 : ℝ := c0 * (max 1 v0⁻¹) ^ X.K
  let Λ : ℝ := L ^ (3 * A0)
  let U : ℝ := (B : ℝ) ^ X.K
  let q : ℝ := 16 * (2 * Ct + 1) * Cc
  let δ : ℝ := f⁻¹ + k.Y ^ (-(0.1 : ℝ))
  let u : ℝ := f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ))
  let H : ℝ := (q + Cx) * U * Λ
  have hη0 : 0 ≤ ηm := (abs_nonneg (k.η 0)).trans (hη 0)
  have hψ0 : 0 ≤ ψm := (abs_nonneg (k.ψ1 0)).trans (hψ 0)
  have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
  have hw1 : 1 ≤ (max 1 v0⁻¹) ^ X.K := one_le_pow₀ (le_max_left _ _)
  have hc01 : c0 ≤ c1 := le_mul_of_one_le_right hc0 hw1
  have hc1 : 0 ≤ c1 := hc0.trans hc01
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have heT : e ≤ T := heps
  have hT1 : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hc0T : c0 ≤ c1 * T := hc01.trans (le_mul_of_one_le_right hc1 hT1)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hL _
  have hYpos : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have hCc : 0 ≤ Cc := by
    have hh : 0 ≤ Cc * (Λ / k.Y) := by
      simpa only [Λ, mul_div_assoc] using
        (norm_nonneg (PsiComp k (0, 0) (0, 0) 0 0 0)).trans (hcomp (0, 0) (0, 0) 0 0 0)
    have hp : 0 < Λ / k.Y := div_pos hΛ hYpos
    nlinarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hU1 : 1 ≤ U := one_le_pow₀ (by exact_mod_cast hB)
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  obtain ⟨hd0, hu0, hdu, hdu2⟩ := comp_powers f k.Y hf hY
  change 0 ≤ δ at hd0
  change 0 ≤ u at hu0
  change δ ≤ u at hdu
  change δ ≤ u ^ 2 at hdu2
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (add_nonneg hq hCx) hU0) hΛ.le
  let Mr := MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B
  let Mc := MB (setup X) (AAAof (setup X) good (kComp X k)) St I B
  have hrF : ∀ t, colW (setup X) Mr t ≤ c1 * T := by
    intro t
    by_cases hI : I = ∅
    · subst I
      exact (hF0 X k ηm ψm good hη hψ St B t).trans hc0T
    · exact (hF1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I
        (Finset.nonempty_iff_ne_empty.mpr hI) B t).trans (mul_le_mul_of_nonneg_left heT hc1)
  have hrBk : ∀ s, rowW (setup X) Mr s ≤ c1 * T := by
    intro s
    by_cases hSt : St = ∅
    · subst St
      exact (hBk0 X k ηm ψm good hη hψ I B s).trans hc0T
    · exact (hBk1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I
        (Finset.nonempty_iff_ne_empty.mpr hSt) B s).trans (mul_le_mul_of_nonneg_left heT hc1)
  have hr : IsBound Mr (c1 * Real.sqrt T * Real.sqrt e) := by
    by_cases hI : I = ∅
    · have hSt : St.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro hh
        exact hdirty ⟨hh, hI⟩)
      have hh := schur_pair hs (setup X) B Mr c1 T e hc1 hT0 he0 hrF
        (hBk1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I hSt B)
      convert hh using 1 <;> ring
    · exact schur_pair hs (setup X) B Mr c1 e T hc1 he0 hT0
        (hF1 X k f v0 ηm ψm good hBand hv0 hV hf hw hη hψ hg St I
          (Finset.nonempty_iff_ne_empty.mpr hI) B) hrBk
  have hsmallF (hI : I.Nonempty) : ∀ t, colW (setup X) Mc t ≤ H * δ := by
    intro t
    exact (hCF St I hI t).trans (comp_small q Cx U Λ δ hq hU0 hΛ.le hd0)
  have hsmallB (hSt : St.Nonempty) : ∀ s, rowW (setup X) Mc s ≤ H * δ := by
    intro s
    exact (hCB St I hSt s).trans (comp_small q Cx U Λ δ hq hU0 hΛ.le hd0)
  have hc : IsBound Mc (H * u) := by
    by_cases hI : I = ∅
    · have hSt : St.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
        intro hh
        exact hdirty ⟨hh, hI⟩)
      apply schur_mixed hs (setup X) B Mc H δ u hH hu0 hdu2
      · intro t
        subst I
        exact (hC0 X k L A0 Cc Ct good hY hCt hcomp hsupport St B t).trans
          (comp_large q Cx U Λ hq hCx hU1 hΛ.le)
      · exact hsmallB hSt
    · have hIn : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
      by_cases hSt : St = ∅
      · apply schur_mixed_swap hs (setup X) B Mc H δ u hH hu0 hdu2 (hsmallF hIn)
        intro s
        subst St
        exact (hCB0 X k L A0 Cc Ct good hY hCt hcomp hsupport I B s).trans
          (comp_large q Cx U Λ hq hCx hU1 hΛ.le)
      · apply isBound_mono (schur_equal hs (setup X) B Mc (H * δ)
          (mul_nonneg hH hd0) (hsmallF hIn)
          (hsmallB (Finset.nonempty_iff_ne_empty.mpr hSt)))
        exact mul_le_mul_of_nonneg_left hdu hH
  have hsum : c1 * Real.sqrt T * Real.sqrt e + H * u ≤
      (c1 * Real.sqrt T + (q + Cx)) * (Real.sqrt e + U * Λ * u) := by
    calc
      _ = (c1 * Real.sqrt T) * Real.sqrt e + (q + Cx) * (U * Λ * u) := by
        dsimp [H]
        ring
      _ ≤ _ := final_sum (c1 * Real.sqrt T) (q + Cx) (Real.sqrt e) (U * Λ * u)
        (mul_nonneg hc1 (Real.sqrt_nonneg T)) (add_nonneg hq hCx)
        (Real.sqrt_nonneg e) (mul_nonneg (mul_nonneg hU0 hΛ.le) hu0)
  have hfinal := isBound_mono (isBound_sub hr hc) hsum
  rw [MB_kPsi]
  convert hfinal using 1 <;> dsimp [Mr, Mc, c1, c0, T, q, e, U, Λ, u] <;> ring

end Dirty.Norm279
