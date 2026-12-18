import C2Entries
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators
lemma e_quarter : e (1/4) = Complex.I := by
  unfold e
  convert Complex.exp_pi_div_two_mul_I using 1
  push_cast
  ring
lemma e_neg_quarter : e (-1/4) = -Complex.I := by
  have h := e_star (1/4)
  rw [e_quarter] at h
  norm_num at h ⊢
  exact h.symm
lemma E_empty (R : Type) (W : Finset ℤ) (F : ℝ → Matrix R R ℂ) : E W ∅ F = 0 := by
  ext x y; simp [E]
lemma E_zero (R : Type) (W : Finset ℤ) (S : Set ℝ) :
    E W S (fun _ => (0 : Matrix R R ℂ)) = 0 := by
  ext x y; simp [E]
lemma E_one (W : Finset ℤ) :
    E W (Ico 0 1) oneFamily = (1 : Matrix (Fin 1 × W) (Fin 1 × W) ℂ) := by
  classical
  ext ⟨k,b⟩ ⟨l,a⟩
  simp only [E, oneFamily, one_mul, integral_phase, Matrix.one_apply]
  have hkl : k = l := Subsingleton.elim _ _
  subst l
  congr 1
  simp only [Prod.mk.injEq, true_and, Subtype.val_inj, eq_comm]
lemma one_bound (t : ℝ) : Reg.IsBound (oneFamily t) 1 := by
  have h : oneFamily t = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; change (1:ℂ) = if i=j then 1 else 0; rw [if_pos (Subsingleton.elim i j)]
  rw [h]
  exact ⟨by norm_num, fun x => by simp⟩
lemma nonvac : C2NonVac := by
  refine ⟨by norm_num, measurableSet_Ico, Ico_subset_Icc_self,
    fun k l => continuousOn_const, fun t ht => one_bound t,
    by simp, by simp, E_one oneFreq, ?_⟩
  rw [E_one]
  intro h
  have hh := congrFun (congrFun h (0, ⟨0, by simp [oneFreq]⟩)) (0, ⟨0, by simp [oneFreq]⟩)
  simpa using hh
lemma pins : DefsPins := by
  refine ⟨e_zero, e_quarter, e_neg_quarter, ?_, ?_, E_empty, E_zero, E_one twoFreqs, ?_, ?_⟩
  · simpa [phase] using e_quarter
  · unfold phase
    norm_num
    have h := e_neg_quarter
    norm_num at h
    exact h
  · intro h; linarith [h.1]
  · intro h
    have hh := h.2 (fun _ => 1)
    norm_num [Reg.normSq] at hh
end C2P
