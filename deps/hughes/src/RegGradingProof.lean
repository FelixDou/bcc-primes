import RegFibres

set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

theorem prod_partition {α : Type} [DecidableEq α] (R E : Finset α)
    (hE : E ⊆ R) (f g : α → ℂ) :
    (∏ p ∈ R, if p ∈ E then f p else g p) =
      (∏ p ∈ E, f p) * ∏ p ∈ R \ E, g p := by
  rw [← Finset.prod_sdiff hE]
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    simp [hp]
  · apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_sdiff.mp hp).2]

theorem secEnt_tensor (D : Setup) (s : State D) (E : Finset D.S)
    (hE : E ⊆ regs s) (ω ω' : Omega D) :
    secEnt D s E ω ω' = ∏ p : ↑(regs s),
      if p.1 ∈ E then Qvac D p.1 (ω p.1) (ω' p.1)
      else Pvac D p.1 (ω p.1) (ω' p.1) := by
  rw [Finset.prod_coe_sort (regs s) (fun p => if p ∈ E then Qvac D p (ω p) (ω' p) else Pvac D p (ω p) (ω' p)), prod_partition _ _ hE]
  rfl

theorem sector_column (D : Setup) (s : State D) (E : Finset D.S)
    (hE : E ⊆ regs s) (ω : Omega D) (q : Quad D) (hq : q.1.1 = s) :
    (∑ w : RegAt D s, secEnt D s E ω (makeReg D s w).1.2 *
      iota D (makeReg D s w) q) =
      if E = exc q then (∏ p : ↑(regs s), frame D p.1 (ω p.1) (q.1.2 p.1)) else 0 := by
  classical
  simp only [secEnt_tensor D s E hE, iota_reg_at, hq, ite_true]
  have ht (w : RegAt D s) :
      (∏ p : ↑(regs s), if p.1 ∈ E then Qvac D p.1 (ω p.1) ((makeReg D s w).1.2 p.1)
        else Pvac D p.1 (ω p.1) ((makeReg D s w).1.2 p.1)) *
        (∏ p : ↑(regs s), frame D p.1 (w p) (q.1.2 p.1)) =
      ∏ p : ↑(regs s), (if p.1 ∈ E then Qvac D p.1 (ω p.1) (w p)
        else Pvac D p.1 (ω p.1) (w p)) * frame D p.1 (w p) (q.1.2 p.1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    simp [makeReg, p.2]
  simp_rw [ht]
  rw [← Fintype.prod_sum (fun (p : ↑(regs s)) (b : D.L p.1) =>
    (if p.1 ∈ E then Qvac D p.1 (ω p.1) b else Pvac D p.1 (ω p.1) b) *
      frame D p.1 b (q.1.2 p.1))]
  have hloc (p : ↑(regs s)) :
      (∑ b : D.L p.1, (if p.1 ∈ E then Qvac D p.1 (ω p.1) b
        else Pvac D p.1 (ω p.1) b) * frame D p.1 b (q.1.2 p.1)) =
      if (p.1 ∈ E ↔ p.1 ∈ exc q) then frame D p.1 (ω p.1) (q.1.2 p.1) else 0 := by
    have h := proj_frame D p.1 (ω p.1) (q.1.2 p.1) (decide (p.1 ∈ E))
    by_cases hp : p.1 ∈ E <;> cases hf : q.1.2 p.1 <;> simpa [hp, hf, exc] using h
  simp_rw [hloc]
  rw [Finset.prod_ite_zero]
  have heq : (∀ p : ↑(regs s), p ∈ Finset.univ → (p.1 ∈ E ↔ p.1 ∈ exc q)) ↔ E = exc q := by
    constructor
    · intro h
      apply Finset.ext
      intro p
      by_cases hp : p ∈ regs s
      · exact h ⟨p,hp⟩ (Finset.mem_univ _)
      · have hpE : p ∉ E := fun h => hp (hE h)
        have hpq : p ∉ exc q := fun h => hp (by simpa [hq] using exc_subset D q h)
        simp [hpE, hpq]
    · intro h p _
      rw [h]
  simp only [heq]

theorem grading_main : LiftGrading := by
  classical
  intro D B
  ext x q
  rw [Matrix.mul_apply, sum_reg]
  simp only [PiB, makeReg]
  -- State support first; all remaining sums are over the free register coordinates.
  have hsum :
      (∑ s : State D, ∑ w : RegAt D s,
        (if x.1.1 = s then ∑ E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B),
          secEnt D x.1.1 E x.1.2 (makeReg D s w).1.2 else 0) *
        iota D (makeReg D s w) q) =
      ∑ w : RegAt D x.1.1,
        (∑ E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B),
          secEnt D x.1.1 E x.1.2 (makeReg D x.1.1 w).1.2) *
        iota D (makeReg D x.1.1 w) q := by
    simp [ite_mul]
  change _ = (iota D * FB D B) x q
  rw [hsum]
  by_cases hq : q.1.1 = x.1.1
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have ht (E : Finset D.S) (hE : E ∈ (regs x.1.1).powerset.filter (fun E => E.card ≤ B)) :=
      sector_column D x.1.1 E (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) x.1.2 q hq
    rw [Finset.sum_congr rfl ht]
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_powerset]
    have he : exc q ⊆ regs x.1.1 := by simpa [hq] using exc_subset D q
    simp only [he, true_and]
    rw [FB, Matrix.mul_diagonal]
    have hi : iota D x q = ∏ p : ↑(regs x.1.1), frame D p.1 (x.1.2 p.1) (q.1.2 p.1) := by
      rw [iota, if_pos hq.symm]
      exact (Finset.prod_coe_sort (regs x.1.1) (fun p => frame D p (x.1.2 p) (q.1.2 p))).symm
    rw [hi]
    split_ifs <;> simp
  · have hn : x.1.1 ≠ q.1.1 := Ne.symm hq
    simp only [iota_reg_at, hn, ite_false, mul_zero, Finset.sum_const_zero]
    rw [FB, Matrix.mul_diagonal]
    simp [iota, hn]

end Reg
