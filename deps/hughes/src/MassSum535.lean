import MassJoined535
import MassKernel535
namespace MassSum535
open Reg Count Dirty Engine EngineRoot RootEdge487 RootDecomp479 Finset MeasureTheory
open MassCounts535 MassKernel535
open Classical

lemma box_card (T : ℝ) (hT : 1 ≤ T) : ((boxT T).card : ℝ) ≤ 9 * T^2 := by
  have hf : (0:ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.mpr (by linarith)
  have hc : ((Icc (-⌊T⌋) ⌊T⌋).card : ℝ) = 2 * (⌊T⌋:ℝ) + 1 := by
    rw [Int.card_Icc]
    have hh : (((⌊T⌋ + 1 - -⌊T⌋).toNat : ℕ) : ℤ) = 2 * ⌊T⌋ + 1 := by omega
    exact_mod_cast hh
  have hfloor : (⌊T⌋:ℝ) ≤ T := Int.floor_le T
  have hfl0 : (0:ℝ) ≤ (⌊T⌋:ℝ) := by exact_mod_cast hf
  rw [boxT, card_product, Nat.cast_mul, hc]
  nlinarith

lemma sum_keys (F : Fixed) (X : Data) (k : Kern) (T c : ℝ) (comp rev : Bool)
    (hη : ∀ t, |k.η t| ≤ F.ηm) (hψ : ∀ t, |k.ψ1 t| ≤ F.ψm)
    (hc : ∀ n, ‖k.cmp n‖ ≤ 1)
    (hr : ∀ i : Fin X.K, ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i)) :
    C (setup X)^2 * ∑ p ∈ keys X F.ν T, weight X k comp rev p ≤
      ((boxT T).card : ℝ) * W F * Real.exp (((X.J:ℝ)+2) * H X c) := by
  have hW : 0 ≤ W F := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have heW : 0 ≤ edgeC X * W F := mul_nonneg (edge_nonneg X) hW
  let M := ∑ G ∈ lists X, edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), (1:ℝ)
  have hsum : (∑ p ∈ keys X F.ν T, weight X k comp rev p) ≤
      ((boxT T).card:ℝ) * W F * M := by
    calc (∑ p ∈ keys X F.ν T, weight X k comp rev p)
        ≤ ∑ p ∈ ((boxT T).filter (Cnu F.ν)) ×ˢ (lists X ×ˢ lists X),
            if JoinedG X p.2.1 p.2.2 then edgeC X * W F else 0 := by
          rw [keys, sum_filter]
          apply sum_le_sum
          intro p _
          split_ifs with hh hj hj
          · exact weight_bound F X k hη hψ hc comp rev p
          · exact False.elim (hj hh.1)
          · exact heW
          · exact le_refl 0
      _ = ∑ z ∈ (boxT T).filter (Cnu F.ν), ∑ G ∈ lists X,
          ∑ G' ∈ lists X, if JoinedG X G G' then edgeC X * W F else 0 := by
            rw [sum_product]
            apply sum_congr rfl
            intro z _
            rw [sum_product]
      _ ≤ ∑ z ∈ boxT T, ∑ G ∈ lists X,
          ∑ G' ∈ lists X, if JoinedG X G G' then edgeC X * W F else 0 := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro z _ _
            exact sum_nonneg (fun G _ => sum_nonneg (fun G' _ => by split_ifs <;> positivity))
      _ = ((boxT T).card:ℝ) * W F * M := by
        simp_rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul]
        dsimp [M]
        simp only [sum_const, nsmul_eq_mul]
        simp only [mul_sum]
        apply sum_congr rfl
        intro G _
        ring
  have hM : M ≤ ((lists X).card:ℝ) * Real.exp (H X c) := by
    calc M ≤ ∑ G ∈ lists X, Real.exp (H X c) := sum_le_sum (fun G hG => joined_count X c hr G hG)
      _ = _ := by simp
  calc C (setup X)^2 * ∑ p ∈ keys X F.ν T, weight X k comp rev p
      ≤ C (setup X)^2 * (((boxT T).card:ℝ) * W F * M) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ C (setup X)^2 * (((boxT T).card:ℝ) * W F * (((lists X).card:ℝ) * Real.exp (H X c))) := by
      gcongr
    _ = ((boxT T).card:ℝ) * W F * (C (setup X)^2 * ((lists X).card:ℝ)) * Real.exp (H X c) := by ring
    _ ≤ ((boxT T).card:ℝ) * W F * Real.exp (((X.J:ℝ)+1)*H X c) * Real.exp (H X c) := by
      gcongr
      exact full_count X c hr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

end MassSum535
