import ModuliSieveCore

namespace ModuliSieveDecay
open Finset ModuliPlan ModuliSieveCore

lemma cutoff_le {B x : ℝ} (hL : 1 ≤ Real.log x) :
    1 ≤ W B x ∧ (z B x : ℝ) ≤ 2*W B x := by
  have hW : 1 ≤ W B x := Real.one_le_rpow hL (by linarith [le_max_right B 1])
  refine ⟨hW, ?_⟩
  have hz : (z B x : ℝ) ≤ W B x+1 := by
    unfold z
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ W B x)]
  linarith

lemma ap_budget {Ks B κ x : ℝ} (N : ℕ) (hKs : 1 ≤ Ks) (hκ : 0 < κ)
    (hL : 1 ≤ Real.log x) :
    wLast N κ x ^ (-apPower Ks B κ) * (sieveD Ks B x)^(2 : ℕ) ≤
      (2 : ℝ) ^ (2 * sieveS Ks) * Real.log x ^ (-2 : ℝ) := by
  let L := Real.log x
  let s := sieveS Ks
  let m := max B 1
  let A2 := apPower Ks B κ
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith [sieveS_ge hKs]
  have hA : 0 < A2 := apPower_pos hKs hκ B
  have hm : 1 ≤ m := le_max_right _ _
  have ht : 0 < L ^ k κ := Real.rpow_pos_of_pos hL0 _
  have hw : L ^ k κ ≤ wLast N κ x := by
    unfold wLast w
    change L ^ k κ ≤ L ^ k κ * (16 : ℝ)^N
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := N)]
  have hz0 : 0 ≤ (z B x : ℝ) := Nat.cast_nonneg _
  have hD : (sieveD Ks B x)^(2 : ℕ) ≤ (2 : ℝ)^(2*s) * L^(2*s*m) := by
    calc
      (sieveD Ks B x)^(2 : ℕ) = (z B x : ℝ)^(2*s) := by
        unfold sieveD
        rw [Real.rpow_pow_comm hz0, ← Real.rpow_natCast (z B x : ℝ) 2, ← Real.rpow_mul hz0]
        norm_num
        rfl
      _ ≤ (2*W B x)^(2*s) :=
        Real.rpow_le_rpow hz0 (cutoff_le hL).2 (by positivity)
      _ = (2 : ℝ)^(2*s) * L^(2*s*m) := by
        unfold W
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _)]
        rw [← Real.rpow_mul hL0.le]
        rw [show max B 1 * (2*s) = 2*s*m by dsimp [m]; ring]
  have hp : wLast N κ x ^ (-A2) ≤ L^(-(2*s*m+2)) := by
    calc
      _ ≤ (L^k κ)^(-A2) := Real.rpow_le_rpow_of_nonpos ht hw (by linarith)
      _ = L^(-(2*s*m+2)) := by
        rw [← Real.rpow_mul hL0.le]
        congr 1
        dsimp [A2, apPower, s, m]
        field_simp [ne_of_gt (k_pos hκ)]
  have hprod : L^(-(2*s*m+2)) * L^(2*s*m) = L^(-2 : ℝ) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  calc
    _ ≤ L^(-(2*s*m+2)) * ((2 : ℝ)^(2*s) * L^(2*s*m)) := by
      apply mul_le_mul hp hD
      · positivity
      · exact Real.rpow_nonneg hL0.le _
    _ = (2 : ℝ)^(2*s) * L^(-2 : ℝ) := by
      calc
        _ = (2 : ℝ)^(2*s) * (L^(-(2*s*m+2)) * L^(2*s*m)) := by ring
        _ = _ := congrArg (fun t : ℝ => (2 : ℝ)^(2*s) * t) hprod
    _ = _ := rfl

end ModuliSieveDecay
