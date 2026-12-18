import EndKKConj577
import EndBijRemaining577
import EndScaleId577

namespace ComposeScale577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
-- Local elaborator hint only; the frozen definition and kernel statement are unchanged.
set_option allowUnsafeReducibility true
attribute [local reducible] Dirty.setup

open Classical in
private theorem partition (X : Data) (A B : ℝ) (f : AState X A B → ℂ) :
    (∑ x, f x) = ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
      ∑ x ∈ Finset.univ.filter (fun x : AState X A B => grpA x = G), f x := by
  classical
  symm
  calc
    _ = ∑ G : Finset (Site X), ∑ x : AState X A B,
        if IsG (setup X) G ∧ grpA x = G then f x else 0 := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr (by ext; simp)
      intro G hG
      by_cases hg : IsG (setup X) G <;> simp [hg]
    _ = ∑ x : AState X A B, f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      have hg : IsG (setup X) (grpA x) := x.2.1
      have he : ∀ G, (IsG (setup X) G ∧ grpA x = G) ↔ grpA x = G := by
        intro G
        constructor
        · exact And.right
        · intro h
          exact ⟨h ▸ hg, h⟩
      simp_rw [he]
      simp

open Classical in
private theorem double_partition (X : Data) (A B : ℝ) (f : AState X A B → AState X A B → ℂ) :
    (∑ x, ∑ y, f x y) =
      ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H),
          ∑ x ∈ Finset.univ.filter (fun x : AState X A B => grpA x = G),
            ∑ y ∈ Finset.univ.filter (fun y : AState X A B => grpA y = H), f x y := by
  classical
  rw [partition X A B (fun x => ∑ y, f x y)]
  apply Finset.sum_congr (by ext; simp)
  intro G hG
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : AState X A B => grpA x = G),
        ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) => IsG (setup X) H),
          ∑ y ∈ Finset.univ.filter (fun y : AState X A B => grpA y = H), f x y := by
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      exact partition X A B (f x)
    _ = _ := Finset.sum_comm

theorem scale (hk : KKConj) (hf : FiberKernel) : ScaleId := by
  classical
  unfold KKConj at hk
  intro X k L A0 ν M N σ α β j hν hY hM hN hi hη hψ hσ hα hβ
  unfold pairStar
  simp_rw [map_sum, map_mul, hk, Finset.mul_sum, ← mul_assoc]
  rw [double_partition X (2 ^ j * k.Y * M) N]
  unfold scaleSum
  apply Finset.sum_congr (by ext; simp)
  intro G hG
  have hg : IsG (setup X) G := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
  simp only [Finset.sum_filter]
  apply Finset.sum_congr (by ext; simp)
  intro H hH
  by_cases hh : IsG (setup X) H
  · simp only [hh, true_and, if_true]
    have hb := hf X k L A0 ν M N σ α β j G H hν hY hM hN hi hη hψ hσ hα hβ hg hh
    simpa only [Finset.mul_sum, ← mul_assoc, Finset.sum_filter, mul_ite, mul_zero] using hb
  · simp only [hh, false_and, if_false]

end ComposeScale577
