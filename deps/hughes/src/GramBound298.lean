import GramSchur298
import GramGeom298

open Matrix
namespace BoxB3

lemma gram_entry (ξ A B : ℝ) (h j : symBox A) :
    (Vmat ξ A B * (Vmat ξ A B)ᴴ) h j =
      ∑ k ∈ symBox B, e ((k : ℝ) * (((h : ℤ) - (j : ℤ) : ℤ) : ℝ) * ξ) := by
  rw [Finset.sum_subtype (symBox B) (fun _ => Iff.rfl)]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vmat, e_mul_conj]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  push_cast
  ring

lemma difference_mem (A : ℝ) (h j : symBox A) :
    (h : ℤ) - (j : ℤ) ∈ symBox (2 * A) := by
  have hh := (mem_symBox A (h : ℤ)).1 h.property
  have hj := (mem_symBox A (j : ℤ)).1 j.property
  rw [mem_symBox, abs_le]
  rw [abs_le] at hh hj
  push_cast
  constructor <;> linarith

lemma gram_rows (ξ A B : ℝ) (hB : 0 ≤ B) (h : symBox A) :
    ∑ j, ‖(Vmat ξ A B * (Vmat ξ A B)ᴴ) h j‖ ≤
      ∑ m ∈ symBox (2 * A), (2 * mterm B ((m : ℝ) * ξ) + 1) := by
  apply Finset.sum_le_sum_of_injOn (fun j : symBox A => (h : ℤ) - (j : ℤ))
  · intro a ha b hb he
    apply Subtype.ext
    dsimp at he
    omega
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact difference_mem A h j
  · intro j hj
    rw [gram_entry]
    have hg := geom_mterm B ((((h : ℤ) - (j : ℤ) : ℤ) : ℝ) * ξ) hB
    simpa only [mul_assoc] using hg
  · intro m hm hnot
    have hn := mterm_nonneg B ((m : ℝ) * ξ) hB
    linarith

lemma gramBound_all_A (ξ A B : ℝ) (hB : 0 ≤ B) :
    Reg.IsBound (Vmat ξ A B)
      (Real.sqrt (∑ h ∈ symBox (2 * A), (2 * mterm B ((h : ℝ) * ξ) + 1))) := by
  classical
  apply bound_of_gram_rows
  · apply Finset.sum_nonneg
    intro m hm
    have hn := mterm_nonneg B ((m : ℝ) * ξ) hB
    linarith
  · exact gram_rows ξ A B hB

theorem gramBound_proof : GramBound := by
  intro ξ A B _ hB
  exact gramBound_all_A ξ A B hB

end BoxB3
