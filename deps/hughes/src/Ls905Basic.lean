import TypeIPlan
import TypeIPins

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

def J (R : ℝ) : Finset ℕ :=
  (range ⌊2 * R⌋₊).filter (fun j => R < ((j + 1 : ℕ) : ℝ))

def mean (R : ℝ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) : ℝ :=
  ∑ j ∈ J R, (1 / ((j + 1).totient : ℝ)) *
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
      (fun ψ => ψ.IsPrimitive), F (j + 1) ψ

def rect (A : Finset ℕ) (H d r : ℕ) (ψ : DirichletCharacter ℂ r)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) : ℂ :=
  ∑ a ∈ A, ∑ h ∈ Icc 1 H,
    (if lo ≤ a * h ∧ a * h ≤ hi then (1 : ℂ) else 0) *
      (if Nat.Coprime a d then ξ a * ψ (a : ZMod r) else 0) *
      (if Nat.Coprime h d then γ h * ψ (h : ZMod r) else 0)

def D (R : ℝ) (Y H : ℕ) : ℝ :=
  R⁻¹ * Real.sqrt (((Y : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * Y) *
    Real.sqrt (((H : ℝ) + 2 * (⌊2 * R⌋₊ : ℝ) ^ 2) * H)

lemma mean_mono {R : ℝ} {F G : (r : ℕ) → DirichletCharacter ℂ r → ℝ}
    (h : ∀ r ψ, F r ψ ≤ G r ψ) : mean R F ≤ mean R G := by
  unfold mean
  gcongr with j hj
  exact h _ _

lemma mean_nonneg {R : ℝ} {F : (r : ℕ) → DirichletCharacter ℂ r → ℝ}
    (h : ∀ r ψ, 0 ≤ F r ψ) : 0 ≤ mean R F := by
  unfold mean
  exact sum_nonneg (fun j hj => mul_nonneg (by positivity)
    (sum_nonneg (fun ψ hψ => h _ ψ)))

lemma mean_sum {ι : Type} (s : Finset ι) (R : ℝ)
    (F : ι → (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    mean R (fun r ψ => ∑ t ∈ s, F t r ψ) = ∑ t ∈ s, mean R (F t) := by
  unfold mean
  simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ (_ + 1))).filter _)
    (t := s), mul_sum]
  exact sum_comm

lemma mean_mul (R b : ℝ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ) :
    mean R (fun r ψ => b * F r ψ) = b * mean R F := by
  unfold mean
  simp_rw [← mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

lemma D_nonneg {R : ℝ} (hR : 0 ≤ R) (Y H : ℕ) : 0 ≤ D R Y H := by
  unfold D
  positivity

end
end Ls905
