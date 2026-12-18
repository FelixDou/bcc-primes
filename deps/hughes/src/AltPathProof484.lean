import RootAltPath479

namespace ModelPath484
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def chain (a : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | n + 1 => a 0 * chain (fun j => a (j + 1)) n

noncomputable def wt (a : ℕ → Matrix ι ι ℂ) (n : ℕ) (p : Fin (n+1) → ι) : ℂ :=
  ∏ j : Fin n, a j (p j.castSucc) (p j.succ)

lemma sum_cons (n : ℕ) (H : (Fin (n+1) → ι) → ℂ) :
    ∑ p, H p = ∑ x : ι, ∑ q : Fin n → ι, H (Fin.cons x q) := by
  exact ((Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => ι))
    (fun u => H (Fin.cons u.1 u.2)) H (fun _ => rfl)).symm).trans (Fintype.sum_prod_type _)

lemma wt_cons (a : ℕ → Matrix ι ι ℂ) (n : ℕ) (x : ι) (p : Fin (n+1) → ι) :
    wt a (n+1) (Fin.cons x p) = a 0 x (p 0) * wt (fun j => a (j+1)) n p := by
  simp [wt, Fin.prod_univ_succ]

lemma chain_paths (n : ℕ) (a : ℕ → Matrix ι ι ℂ) (x y : ι) :
    chain a n x y = ∑ p : Fin (n+1) → ι,
      if p 0 = x ∧ p (Fin.last n) = y then wt a n p else 0 := by
  induction n generalizing a x y with
  | zero =>
    rw [sum_cons]
    by_cases h : x = y
    · subst y
      simp [chain, wt, Matrix.one_apply]
    · have h' : ∀ u : ι, ¬ (u = x ∧ u = y) := by
        intro u hu
        exact h (hu.1.symm.trans hu.2)
      simp [chain, wt, Matrix.one_apply, h, h']
  | succ n ih =>
    rw [chain, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [sum_cons]
    simp only [Fin.cons_zero, Fin.cons_last, wt_cons]
    simp_rw [ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel]
    simp

lemma chain_alt (R : ℕ) (M N : Matrix ι ι ℂ) :
    chain (fun j => if j % 2 = 0 then M else N) (2 * R) = (M * N) ^ R := by
  induction R with
  | zero => simp [chain]
  | succ R ih =>
    rw [show 2 * (R + 1) = (2 * R + 1) + 1 by omega]
    simp only [chain, Nat.zero_mod, ite_true, Nat.zero_add]
    simp only [Nat.reduceMod, Nat.reduceEqDiff, ite_false]
    have h : (fun j : ℕ => if (j + 1 + 1) % 2 = 0 then M else N) =
        (fun j : ℕ => if j % 2 = 0 then M else N) := by
      funext j
      have hm : (j+1+1)%2 = j%2 := by omega
      rw [hm]
    rw [h, ih, pow_succ']
    exact (Matrix.mul_assoc _ _ _).symm

theorem altPath : RootDecomp479.AltPath := by
  intro ι _ _ M R x y
  rw [← chain_alt R M Mᴴ, chain_paths, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with h
  · unfold wt
    apply Finset.prod_congr rfl
    intro j hj
    split_ifs <;> simp_all [Matrix.conjTranspose_apply]
  · rfl

end ModelPath484
