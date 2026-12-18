import RootEdgeKernelSums487

namespace KernelFibres532
open Count Dirty RootEdge487
open scoped BigOperators

lemma tau_bounds {ρ : ℝ} (Z : PositionSet ρ) {z : Vec} (hz : z ∈ Z.points) :
    (1 : ℝ) / 16 ≤ tau ρ z ∧ tau ρ z ≤ 16 := by
  simpa [tau, e1] using Z.ratio_bounds e1 Z.root_mem z hz

lemma fibre_card {ρ : ℝ} (Z : PositionSet ρ) (j : ℤ) :
    (Z.points.filter (fun z => z.2 = j)).card ≤ 16 := by
  classical
  let s := Z.points.filter (fun z => z.2 = j)
  let m : ℤ := ⌈ρ * (j : ℝ) + 1 / 16⌉
  have hm : ρ * (j : ℝ) + 1 / 16 ≤ (m : ℝ) := Int.le_ceil _
  have hi : s.image Prod.fst ⊆ Finset.Icc m (m + 15) := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    have hz' := Finset.mem_filter.mp hz
    have h := tau_bounds Z hz'.1
    simp only [tau, hz'.2] at h
    have hlo : m ≤ z.1 := Int.ceil_le.mpr (by linarith [h.1])
    have hdiff : (z.1 : ℝ) < ((m + 16 : ℤ) : ℝ) := by
      push_cast
      linarith [h.2]
    have hhi : z.1 ≤ m + 15 := by
      have : z.1 < m + 16 := by exact_mod_cast hdiff
      omega
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have hinj : Set.InjOn Prod.fst (↑s : Set Vec) := by
    intro z hz w hw he
    exact Prod.ext he ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
  calc
    s.card = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc m (m + 15)).card := Finset.card_le_card hi
    _ = 16 := by
      rw [Int.card_Icc, show m + 15 + 1 - m = 16 by omega]
      norm_num

end KernelFibres532
