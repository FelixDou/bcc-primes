import MsChain

/-!
Reviewer's local kernel check of the n87 written proof of SplitMu (n82): the height split at
|Im s| = 11, the box premise below, InvLAt at q = 1 with the trivial character above, and
`DirichletCharacter.LFunction_modOne_eq` to pass from `L(·, χ mod 1)` to `riemannZeta`.
-/

namespace RevSplit743

open ArcsMS ArcsMSCore ArcsMSChain Complex

theorem splitMu : ArcsMSChain.SplitMu := by
  unfold ArcsMSChain.SplitMu
  intro A C1 C X0 δ0 C0 hInv hBox X hX hLA σ₁ α T hd0 hdl hσα hα2 hT0 hT2X s hs
  unfold InvLAt at hInv
  rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
  obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hs
  have habs : |s.im| ≤ T := abs_le.mpr ⟨him1, him2⟩
  by_cases h11 : |s.im| ≤ 11
  · obtain ⟨hz, hb⟩ := hBox s (by linarith) (by linarith) h11
    exact ⟨hz, le_trans hb (le_max_left _ _)⟩
  · replace h11 : 11 < |s.im| := not_le.mp h11
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log X ^ A := by rw [Nat.cast_one]; exact hLA
    obtain ⟨hL, hLb⟩ := hInv X hX 1 (1 : DirichletCharacter ℂ 1) hq s.re s.im (by linarith) h11.le
      (by linarith)
    rw [Complex.re_add_im, DirichletCharacter.LFunction_modOne_eq] at hL hLb
    have hs1 : s ≠ 1 := by
      rintro rfl
      norm_num at h11
    refine ⟨fun _ => hL, ?_⟩
    have hinv : invZ s = (riemannZeta s)⁻¹ := by
      rw [invZ, Function.update_of_ne hs1]
    rw [hinv]
    exact le_trans hLb (le_max_right _ _)

end RevSplit743
