import NSTail1191

/-!
# NSTailSum1201 (fallback for n49 only): `NoShiuPlan.BandTailNS` from exactly `NoShiuPlan.FullRange`

Use only if no node holds `CofTII.TailSum`. Lines 1-66 of Cofactor's F982Sum.lean
(sha256 8ba5f306...), i.e. natIntFb, fbMajorant, WX_nonneg and tailSum, copied unchanged except for the
fresh namespace; the rest of that file (bandTail, which takes BandShiu and ShiuTau3 as premises, and
dyadicUnique) is left out, so no Shiu name occurs outside this comment. Then the reviewed
`NSTail1191.bandTailNS_of : CofTII.TailSum → FullRange → BandTailNS` is applied.
-/

namespace NSTailSum1201

open Dirty EngineEnd ArcsAL Finset CofTII

theorem natIntFb : NatIntFb := by
  intro X ξ γ h hh
  unfold TypeI.Fb
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change (if aval a ∣ h.toNat then sig ξ (aval a) * γ (h.toNat / aval a) else 0) = _
  generalize aval a = Q
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, h = (N : ℤ) := ⟨h.toNat, (Int.toNat_of_nonneg hh.le).symm⟩
  have hN : 0 < N := by exact_mod_cast hh
  simp only [Int.toNat_natCast]
  by_cases hd : Q ∣ N
  · have hd' : (Q : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have hQ : 0 < Q := Nat.pos_of_dvd_of_pos hd hN
    have hq : 0 < N / Q := Nat.div_pos (Nat.le_of_dvd hN hd) hQ
    have hcast : ((N : ℤ) / (Q : ℤ)) = ((N / Q : ℕ) : ℤ) := by push_cast; rfl
    have hG : Gam γ ((N : ℤ) / (Q : ℤ)) = γ (N / Q) := by
      unfold Gam; rw [hcast, ite_eq_left_iff.mpr (fun h => absurd (by exact_mod_cast hq) h), Int.toNat_natCast]
    simp only [hd, hd', ite_true, hG]
  · have hd' : ¬ (Q : ℤ) ∣ (N : ℤ) := fun h' => hd (Int.natCast_dvd_natCast.mp h')
    simp only [hd, hd', ite_false]

theorem sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun p _ => hξ p)

theorem gam_norm_le (γ : ℕ → ℂ) (hγ : ∀ t, ‖γ t‖ ≤ 1) (z : ℤ) : ‖Gam γ z‖ ≤ 1 := by
  unfold Gam; split_ifs
  · exact hγ _
  · simp

theorem fbMajorant : FbMajorant := by
  intro X ξ γ h hh hξ hγ
  rw [natIntFb X ξ γ h hh]
  unfold CofPlan.WX
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  by_cases hd : ((aval a : ℕ) : ℤ) ∣ h
  · simp only [hd, ite_true, norm_mul]
    calc ‖sig ξ (aval a)‖ * ‖Gam γ (h / ↑(aval a))‖ ≤ 1 * 1 :=
          mul_le_mul (sig_norm_le ξ hξ _) (gam_norm_le γ hγ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp only [hd, ite_false, norm_zero, le_refl]

theorem WX_nonneg (X : Data) (N : ℤ) : 0 ≤ CofPlan.WX X N := by
  unfold CofPlan.WX
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem tailSum : TailSum := by
  intro X ξ γ fa ν x H f g hH hξ hγ hpos hfg
  unfold CofPlan.Sfa
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  rw [← sub_mul, norm_mul]
  have h1 := fbMajorant X ξ γ _ (hpos n hn) hξ hγ
  have h2 := hfg n hn
  have hW := WX_nonneg X (↑fa * ↑n + ν)
  calc ‖f n - g n‖ * ‖TypeI.Fb X (sig ξ) γ (↑fa * ↑n + ν).toNat‖
      ≤ (↑n.divisors.card ^ 3 / H) * CofPlan.WX X (↑fa * ↑n + ν) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ↑n.divisors.card ^ 3 * CofPlan.WX X (↑fa * ↑n + ν) / H := by ring


theorem bandTailNS_from (hFR : NoShiuPlan.FullRange) : NoShiuPlan.BandTailNS :=
  NSTail1191.bandTailNS_of tailSum hFR

end NSTailSum1201
