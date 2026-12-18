import RegLocal

namespace Reg
open Matrix
open scoped BigOperators

abbrev RegAt (D : Setup) (s : State D) := (p : ↑(regs s)) → D.L p.1
abbrev QuadAt (D : Setup) (s : State D) := (p : ↑(regs s)) → Option (D.L p.1)

abbrev makeReg (D : Setup) (s : State D) (w : RegAt D s) : RegBasis D :=
  ⟨(s, fun p => if hp : p ∈ regs s then w ⟨p, hp⟩ else D.line (pos s) p), by
    intro p hp
    simp [regs, hp]⟩

abbrev makeQuad (D : Setup) (s : State D) (f : QuadAt D s) : Quad D :=
  ⟨(s, fun p => if hp : p ∈ regs s then f ⟨p, hp⟩ else none), by
    intro p hp
    simp [regs, hp]⟩

def regEquiv (D : Setup) : (Σ s : State D, RegAt D s) ≃ RegBasis D where
  toFun x := makeReg D x.1 x.2
  invFun x := ⟨x.1.1, fun p => x.1.2 p.1⟩
  left_inv := by
    rintro ⟨s,w⟩
    simp only [makeReg]
    congr
    funext p
    simp [p.2]
  right_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext p
      dsimp [makeReg]
      split_ifs with hp
      · rfl
      · exact (x.2 p (by simpa [regs] using hp)).symm

def quadEquiv (D : Setup) : (Σ s : State D, QuadAt D s) ≃ Quad D where
  toFun x := makeQuad D x.1 x.2
  invFun x := ⟨x.1.1, fun p => x.1.2 p.1⟩
  left_inv := by
    rintro ⟨s,f⟩
    simp only [makeQuad]
    congr
    funext p
    simp [p.2]
  right_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext p
      dsimp [makeQuad]
      split_ifs with hp
      · rfl
      · exact (x.2 p (by simpa [regs] using hp)).symm

theorem sum_reg (D : Setup) (F : RegBasis D → ℂ) :
    ∑ x, F x = ∑ s : State D, ∑ w : RegAt D s, F (makeReg D s w) := by
  rw [← (regEquiv D).sum_comp F, Fintype.sum_sigma]
  rfl

theorem sum_quad (D : Setup) (F : Quad D → ℂ) :
    ∑ q, F q = ∑ s : State D, ∑ f : QuadAt D s, F (makeQuad D s f) := by
  rw [← (quadEquiv D).sum_comp F, Fintype.sum_sigma]
  rfl

theorem iota_at (D : Setup) (x : RegBasis D) (s : State D) (f : QuadAt D s) :
    iota D x (makeQuad D s f) =
    if x.1.1 = s then ∏ p : ↑(regs s), frame D p.1 (x.1.2 p.1) (f p) else 0 := by
  classical
  unfold iota
  dsimp only [makeQuad]
  split_ifs with h
  · subst s
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p _
    simp [frame, p.2]
  · simp [h]

theorem iota_reg_at (D : Setup) (s : State D) (w : RegAt D s) (q : Quad D) :
    iota D (makeReg D s w) q =
    if s = q.1.1 then ∏ p : ↑(regs s), frame D p.1 (w p) (q.1.2 p.1) else 0 := by
  classical
  unfold iota
  dsimp only [makeReg]
  split_ifs with h
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p _
    simp [frame, p.2]
  · simp [h]

@[simp] theorem star_iota (D : Setup) (x : RegBasis D) (q : Quad D) :
    star (iota D x q) = iota D x q := by
  classical
  unfold iota
  split_ifs <;> simp only [star_prod, star_zero]
  apply Finset.prod_congr rfl
  intro p _
  change star (frame D p (x.1.2 p) (q.1.2 p)) = _
  rw [star_frame]
  rfl

theorem exc_subset (D : Setup) (q : Quad D) : exc q ⊆ regs q.1.1 := by
  intro p hp
  simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [regs, Finset.mem_compl]
  intro hg
  rw [q.2 p hg] at hp
  contradiction

theorem PiB_selfadjoint (D : Setup) (B : ℕ) : (PiB D B)ᴴ = PiB D B := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, PiB]
  by_cases h : x.1.1 = y.1.1
  · have hh : regs x.1.1 = regs y.1.1 := congrArg regs h
    simp only [h, ite_true, star_sum, secEnt, star_mul, star_prod, Qvac_star, Pvac_star]
    apply Finset.sum_congr rfl
    intro E _
    rw [mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro p _
      exact Qvac_symm D p _ _
  · simp [h, Ne.symm h]

end Reg
