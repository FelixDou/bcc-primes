import BCcentre737
import LogBranch737

/-!
# A midpoint three-circles argument

On the annulus 9/10 ≤ |z| ≤ 27/20 use the maximum principle for
g(c+z) g(c+w²/z).  At |w| ≤ 11/10 the reflected point interchanges
the bounds on the two circles.  No choice of logarithm enters this lemma.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace BCC.Circles

open Complex Metric Set

lemma midpoint (g : ℂ → ℂ) (c : ℂ)
    (hd : DifferentiableOn ℂ g (ball c (7/5)))
    {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B)
    (hi : ∀ z : ℂ, ‖z-c‖ ≤ 9/10 → ‖g z‖ ≤ A)
    (ho : ∀ z : ℂ, ‖z-c‖ ≤ 27/20 → ‖g z‖ ≤ B)
    (x : ℂ) (hx : ‖x-c‖ ≤ 11/10) :
    ‖g x‖ ^ 2 ≤ A*B := by
  by_cases hx' : ‖x-c‖ ≤ 9/10
  · rw [sq]
    exact mul_le_mul (hi _ hx') ((hi _ hx').trans hab) (norm_nonneg _) ha
  let w := x-c
  let S := {z : ℂ | 9/10 ≤ ‖z‖ ∧ ‖z‖ ≤ 27/20}
  let G := fun z : ℂ => g (c+z) * g (c+w^2/z)
  have hw : 9/10 < ‖w‖ := lt_of_not_ge hx'
  have hw' : ‖w‖ ≤ 11/10 := hx
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hS : IsClosed S := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hB : Bornology.IsBounded S := by
    refine (isBounded_closedBall (x := (0:ℂ)) (r := (27/20:ℝ))).subset ?_
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hz.2
  have h2 (z : ℂ) (hz : z ∈ S) : ‖w^2/z‖ ≤ 27/20 := by
    have hz' := hz.1
    rw [norm_div, norm_pow, div_le_iff₀ (by linarith : 0 < ‖z‖)]
    nlinarith [norm_nonneg w]
  have hdG : DifferentiableOn ℂ G S := by
    intro z hz
    have hz' := hz.1
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hc : c+z ∈ ball c (7/5) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith [hz.2]
    have hc' : c+w^2/z ∈ ball c (7/5) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith [h2 z hz]
    have he := (hd.differentiableAt (isOpen_ball.mem_nhds hc)).comp z
      (show DifferentiableAt ℂ (fun t : ℂ => c+t) z by fun_prop)
    have he' := (hd.differentiableAt (isOpen_ball.mem_nhds hc')).comp z
      (show DifferentiableAt ℂ (fun t : ℂ => c+w^2/t) z by fun_prop)
    exact (he.mul he').differentiableWithinAt
  have hd' : DiffContOnCl ℂ G S :=
    ⟨hdG, by rw [hS.closure_eq]; exact hdG.continuousOn⟩
  have hfront : ∀ z ∈ frontier S, ‖G z‖ ≤ A*B := by
    intro z hz
    have hzs : z ∈ S := hS.frontier_subset hz
    have hb : ‖z‖ = 9/10 ∨ ‖z‖ = 27/20 := by
      by_contra! he
      have h : z ∈ interior S := by
        apply mem_interior_iff_mem_nhds.mpr
        have h₁ := lt_of_le_of_ne hzs.1 (Ne.symm he.1)
        have h₂ := lt_of_le_of_ne hzs.2 he.2
        exact Filter.eventually_of_mem
          ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const) |>.mem_nhds
            (show z ∈ {u : ℂ | 9/10 < ‖u‖} ∩ {u | ‖u‖ < 27/20} from ⟨h₁,h₂⟩))
          (fun _ h => ⟨h.1.le,h.2.le⟩)
      exact hz.2 h
    dsimp only [G]
    rw [norm_mul]
    rcases hb with he | he
    · exact mul_le_mul (hi _ (by rw [add_sub_cancel_left,he]))
        (ho _ (by rw [add_sub_cancel_left]; exact h2 z hzs)) (norm_nonneg _) ha
    · have hk : ‖w^2/z‖ ≤ 9/10 := by
        rw [norm_div, norm_pow, he, div_le_iff₀ (by norm_num : (0:ℝ) < 27/20)]
        nlinarith [norm_nonneg w]
      rw [mul_comm]
      exact mul_le_mul (hi _ (by rw [add_sub_cancel_left]; exact hk))
        (ho _ (by rw [add_sub_cancel_left,he])) (norm_nonneg _) ha
  have hmem : w ∈ closure S := subset_closure (show w ∈ S from ⟨hw.le,by linarith⟩)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hB hd' hfront hmem
  have hw2 : w^2/w = w := by field_simp
  have he : c+w = x := by dsimp [w]; ring
  rw [sq]
  simpa only [G, hw2, he, norm_mul] using hmax

end BCC.Circles

