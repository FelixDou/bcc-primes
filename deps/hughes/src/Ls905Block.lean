import Ls905Basic

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

lemma rect_separate (A : Finset ℕ) (H d r lo hi m : ℕ)
    (ψ : DirichletCharacter ℂ r) (ξ γ : ℕ → ℂ)
    (c : Fin m → ℂ) (u v : Fin m → ℕ → ℂ)
    (hA : ∀ a ∈ A, 1 ≤ a)
    (hsep : ∀ a h : ℕ, 1 ≤ a → 1 ≤ h → h ≤ H →
      (if lo ≤ a * h ∧ a * h ≤ hi then (1 : ℂ) else 0) =
        ∑ t, c t * u t a * v t h) :
    rect A H d r ψ ξ γ lo hi =
      ∑ t, c t *
        (∑ a ∈ A, if Nat.Coprime a d then (ξ a * u t a) * ψ (a : ZMod r) else 0) *
        (∑ h ∈ Icc 1 H, if Nat.Coprime h d then (γ h * v t h) * ψ (h : ZMod r) else 0) := by
  unfold rect
  calc
    _ = ∑ a ∈ A, ∑ h ∈ Icc 1 H, ∑ t,
        c t * u t a * v t h *
          (if Nat.Coprime a d then ξ a * ψ (a : ZMod r) else 0) *
          (if Nat.Coprime h d then γ h * ψ (h : ZMod r) else 0) := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro h hh
      rw [hsep a h (hA a ha) (mem_Icc.mp hh).1 (mem_Icc.mp hh).2]
      simp_rw [sum_mul]
    _ = ∑ t, ∑ a ∈ A, ∑ h ∈ Icc 1 H,
        c t * u t a * v t h *
          (if Nat.Coprime a d then ξ a * ψ (a : ZMod r) else 0) *
          (if Nat.Coprime h d then γ h * ψ (h : ZMod r) else 0) := by
      simp_rw [sum_comm (s := Icc 1 H) (t := (univ : Finset (Fin m)))]
      rw [sum_comm]
    _ = _ := by
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro h hh
      split_ifs <;> ring

lemma block_bound (hS : Separation) (hD : LsDyadic)
    (R : ℝ) (Y H d lo hi : ℕ) (A : Finset ℕ) (ξ γ : ℕ → ℂ)
    (hR : 1 ≤ R) (hY : 1 ≤ Y) (hd : 1 ≤ d) (hA : A ⊆ Ioc Y (2 * Y))
    (hξ : ∀ n, ‖ξ n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) :
    mean R (fun r ψ => ‖rect A H d r ψ ξ γ lo hi‖) ≤
      4 * (1 + Real.log ((H : ℝ) + 1)) * D R Y H := by
  by_cases hH : H = 0
  · subst H
    simp [mean, rect, D]
  obtain ⟨m, c, u, v, hm, hu, hv, hc, he⟩ := hS H lo hi (by omega) hlo hlh
  have hα (t : Fin m) (n : ℕ) : ‖ξ n * u t n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hξ n) (hu t n) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hβ (t : Fin m) (n : ℕ) : ‖γ n * v t n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hγ n) (hv t n) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  let F : Fin m → (r : ℕ) → DirichletCharacter ℂ r → ℝ := fun t r ψ =>
    ‖∑ a ∈ A, if Nat.Coprime a d then (ξ a * u t a) * ψ (a : ZMod r) else 0‖ *
      ‖∑ h ∈ Icc 1 H, if Nat.Coprime h d then (γ h * v t h) * ψ (h : ZMod r) else 0‖
  have hFD (t : Fin m) : mean R (F t) ≤ D R Y H :=
    hD R Y H d A (fun n => ξ n * u t n) (fun n => γ n * v t n)
      hR hY hd hA (hα t) (hβ t)
  calc
    _ ≤ mean R (fun r ψ => ∑ t, ‖c t‖ * F t r ψ) := by
      apply mean_mono
      intro r ψ
      rw [rect_separate A H d r lo hi m ψ ξ γ c u v
        (fun a ha => by have := (mem_Ioc.mp (hA ha)).1; omega) he]
      exact (norm_sum_le _ _).trans_eq (by simp [F, norm_mul, mul_assoc])
    _ = ∑ t, ‖c t‖ * mean R (F t) := by
      rw [mean_sum]
      apply sum_congr rfl
      intro t ht
      exact mean_mul _ _ _
    _ ≤ ∑ t, ‖c t‖ * D R Y H :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hFD t) (norm_nonneg _))
    _ = (∑ t, ‖c t‖) * D R Y H := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (D_nonneg (by linarith) Y H)

end
end Ls905
