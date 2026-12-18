import PairTargets

/-! unit audit : G (eq:goodremoved, the paper lines 1027-1030), exact form.
Proof of the frozen EnginePair.G (n17) by the triangle inequality. -/

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

namespace PairGProof541

theorem pair_sub (X : Data) {A B : ℝ} (M M' : Matrix (AState X A B) (AState X A B) ℂ)
    (f : AState X A B → ℂ) : pairStar X (M - M') f = pairStar X M f - pairStar X M' f := by
  unfold pairStar
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub, ← map_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sub_apply, sub_mul]

theorem kk_sub_aanu (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B) :
    KK X k L A0 ν A B x y - AAnu X k L A0 ν A B x y =
      KK X k L A0 ν A B x y * (badPair X k ν A B x y : ℂ) := by
  unfold AAnu badPair
  split_ifs <;> simp

theorem G_local : EnginePair.G := by
  intro X k L A0 ν A B S f hf
  rw [← pair_sub]
  set M := KK X k L A0 ν A B - AAnu X k L A0 ν A B with hM
  have hb0 : ∀ x y, 0 ≤ badPair X k ν A B x y := fun x y => by
    unfold badPair; split_ifs <;> norm_num
  have hMe : ∀ x y, ‖M x y‖ ≤
      (‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) * badPair X k ν A B x y := by
    intro x y
    rw [hM, Matrix.sub_apply, kk_sub_aanu, norm_mul]
    have hb : ‖(badPair X k ν A B x y : ℂ)‖ = badPair X k ν A B x y := by
      unfold badPair; split_ifs <;> simp
    rw [hb]
    apply mul_le_mul_of_nonneg_right _ (hb0 x y)
    unfold KK; exact norm_sub_le _ _
  rcases isEmpty_or_nonempty (AState X A B) with hE | ⟨⟨x0⟩⟩
  · simp [pairStar, edgeMass]
  · have hS : 0 ≤ S := le_trans (norm_nonneg _) (hf x0)
    unfold pairStar edgeMass
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have key : ‖∑ x, f x * (starRingEnd ℂ) (∑ y, M x y * f y)‖ ≤
        ∑ x, ∑ y, S ^ 2 * ((‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) *
          badPair X k ν A B x y) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, RCLike.norm_conj]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul]
      have h3 := hMe x y
      have h4 := le_trans (norm_nonneg _) h3
      calc ‖f x‖ * (‖M x y‖ * ‖f y‖)
          ≤ S * (((‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) *
              badPair X k ν A B x y) * S) := by
            apply mul_le_mul (hf x) _ (by positivity) hS
            exact mul_le_mul h3 (hf y) (norm_nonneg _) h4
        _ = S ^ 2 * ((‖kNuRaw X k ν A B x y‖ + ‖kNuComp X k L A0 ν A B x y‖) *
              badPair X k ν A B x y) := by ring
    calc C (setup X) ^ 2 * ‖∑ x, f x * (starRingEnd ℂ) (∑ y, M x y * f y)‖
        ≤ C (setup X) ^ 2 * ∑ x, ∑ y, S ^ 2 * ((‖kNuRaw X k ν A B x y‖ +
            ‖kNuComp X k L A0 ν A B x y‖) * badPair X k ν A B x y) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = S ^ 2 * (C (setup X) ^ 2 * ∑ x, ∑ y, ‖kNuRaw X k ν A B x y‖ * badPair X k ν A B x y +
            C (setup X) ^ 2 * ∑ x, ∑ y, ‖kNuComp X k L A0 ν A B x y‖ * badPair X k ν A B x y) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end PairGProof541

