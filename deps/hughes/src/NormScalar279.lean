import NormLinear279
import DirtyT2

namespace Dirty.Norm279
open Reg Matrix

lemma sqrt_pair_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt ((a * b) * (a * c)) ≤ a * Real.sqrt c * Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hc]
    exact le_of_eq (by ring)

lemma sqrt_mixed_le (H δ u : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) (hd : δ ≤ u ^ 2) :
    Real.sqrt (H * (H * δ)) ≤ H * u := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hH hu, ?_⟩
  calc
    H * (H * δ) = H ^ 2 * δ := by ring
    _ ≤ H ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hd (sq_nonneg H)
    _ = _ := (mul_pow H u 2).symm

lemma schur_pair (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : ∀ t, colW D M t ≤ a * b) (hBk : ∀ s, rowW D M s ≤ a * c) :
    IsBound M (a * Real.sqrt c * Real.sqrt b) :=
  isBound_mono (hs D B M (a * b) (a * c) hF hBk) (sqrt_pair_le a b c ha hb hc)

lemma schur_mixed (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (H δ u : ℝ)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hd : δ ≤ u ^ 2)
    (hF : ∀ t, colW D M t ≤ H) (hBk : ∀ s, rowW D M s ≤ H * δ) :
    IsBound M (H * u) :=
  isBound_mono (hs D B M H (H * δ) hF hBk) (sqrt_mixed_le H δ u hH hu hd)

lemma schur_mixed_swap (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (H δ u : ℝ)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hd : δ ≤ u ^ 2)
    (hF : ∀ t, colW D M t ≤ H * δ) (hBk : ∀ s, rowW D M s ≤ H) :
    IsBound M (H * u) := by
  apply isBound_mono (hs D B M (H * δ) H hF hBk)
  simpa only [mul_comm (H * δ) H] using sqrt_mixed_le H δ u hH hu hd

lemma schur_equal (hs : Dirty.Schur) (D : Setup) (B : ℕ)
    (M : Matrix (QuadB D B) (QuadB D B) ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hF : ∀ t, colW D M t ≤ H) (hBk : ∀ s, rowW D M s ≤ H) : IsBound M H := by
  simpa only [Real.sqrt_mul_self hH] using hs D B M H H hF hBk

lemma comp_powers (f Y : ℝ) (hf : 1 ≤ f) (hY : 1 ≤ Y) :
    let δ := f⁻¹ + Y ^ (-(0.1 : ℝ))
    let u := f ^ (-(1 / 2 : ℝ)) + Y ^ (-(0.05 : ℝ))
    0 ≤ δ ∧ 0 ≤ u ∧ δ ≤ u ∧ δ ≤ u ^ 2 := by
  dsimp only
  have hf0 : 0 ≤ f := le_trans zero_le_one hf
  have hY0 : 0 ≤ Y := le_trans zero_le_one hY
  have ha : 0 ≤ f ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hf0 _
  have hb : 0 ≤ Y ^ (-(0.05 : ℝ)) := Real.rpow_nonneg hY0 _
  have ha2 : (f ^ (-(1 / 2 : ℝ))) ^ 2 = f⁻¹ := by
    rw [← Real.rpow_mul_natCast hf0]
    norm_num [Real.rpow_neg_one]
  have hb2 : (Y ^ (-(0.05 : ℝ))) ^ 2 = Y ^ (-(0.1 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hY0]
    norm_num
  have hfstep : f⁻¹ ≤ f ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hYstep : Y ^ (-(0.1 : ℝ)) ≤ Y ^ (-(0.05 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  refine ⟨add_nonneg (inv_nonneg.mpr hf0) (Real.rpow_nonneg hY0 _),
    add_nonneg ha hb, add_le_add hfstep hYstep, ?_⟩
  nlinarith [mul_nonneg ha hb]

lemma comp_large (q x U Λ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hU : 1 ≤ U)
    (hΛ : 0 ≤ Λ) : q * Λ ≤ (q + x) * U * Λ := by
  apply mul_le_mul_of_nonneg_right _ hΛ
  calc
    q ≤ q + x := le_add_of_nonneg_right hx
    _ ≤ (q + x) * U := le_mul_of_one_le_right (add_nonneg hq hx) hU

lemma comp_small (q x U Λ δ : ℝ) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hΛ : 0 ≤ Λ) (hd : 0 ≤ δ) :
    x * U * Λ * δ ≤ ((q + x) * U * Λ) * δ := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hq) hU) hΛ) hd

lemma final_sum (a q r t : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ht : 0 ≤ t) : a * r + q * t ≤ (a + q) * (r + t) := by
  nlinarith [mul_nonneg ha ht, mul_nonneg hq hr]

end Dirty.Norm279
