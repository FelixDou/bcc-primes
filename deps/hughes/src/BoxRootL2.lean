import BoxB1
import BoxB1Algebra
import L2Defs

/-!
Prototype B1 root assembly (Box, n9) from three pieces:
* BoxPieces.DetIdentity (n31, BoxB1Algebra.lean)
* BoxPieces.StripTransport (BoxB1Algebra.lean; node not yet located)
* L2.Main (n35, L2Defs.lean; generic lattice box)
No proof of any piece is used here; they are hypotheses.
-/

namespace BoxRootL2

theorem firstTest_to_L2 (X : Dirty.Data) (zStar : X.Zz.Pos) (D : ℕ) (Y : ℝ)
    (h : Box.FirstTest X zStar D Y) : L2.Test Y (Box.alpha X zStar D) := by
  intro ell h1 h2
  have := h ell h1 h2
  unfold Dirty.dZ at this
  unfold Box.alpha
  rwa [← mul_assoc]

/-- The integer matrix with columns b1, b2. -/
def colMat (b1 b2 : ℤ × ℤ) : Box.Mat := !![b1.1, b2.1; b1.2, b2.2]

lemma act_mul (M N : Box.Mat) (k : Count.Vec) :
    Box.act (M * N) k = Box.act M (Box.act N k) := by
  simp only [Box.act, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

lemma act_colMat (b1 b2 : ℤ × ℤ) (k1 k2 : ℤ) :
    Box.act (colMat b1 b2) (k1, k2) = (k1 * b1.1 + k2 * b2.1, k1 * b1.2 + k2 * b2.2) := by
  have e : Box.act (colMat b1 b2) (k1, k2) =
      (b1.1 * k1 + b2.1 * k2, b1.2 * k1 + b2.2 * k2) := rfl
  rw [e, Prod.mk.injEq]; constructor <;> ring

lemma det_colMat (b1 b2 : ℤ × ℤ) : (colMat b1 b2).det = L2.det b1 b2 := by
  unfold colMat; rw [Matrix.det_fin_two_of]; unfold L2.det; ring

theorem first (h1 : BoxPieces.DetIdentity) (h2 : BoxPieces.StripTransport) (h3 : L2.Main)
    (X : Dirty.Data) (zStar : X.Zz.Pos) (Y Ct : ℝ) (D : ℕ)
    (hY : 1 ≤ Y) (hCt : 0 ≤ Ct) (hD : 1 ≤ D) (hFT : Box.FirstTest X zStar D Y) :
    Box.LatticeFacts Y (Box.alpha X zStar D) ∧ Box.BoxExists X zStar D Y Ct := by
  have ht := firstTest_to_L2 X zStar D Y hFT
  obtain ⟨hLF, b1, b2, A, A', hdet, hA1, hA'1, hAA, hA8, hA'8, hcov⟩ :=
    h3.2 Y (Box.alpha X zStar D) Ct hY hCt ht
  refine ⟨hLF, ?_⟩
  have hY0 : (0 : ℝ) < Y := by linarith
  set B : Box.Mat := BoxPieces.baseMatrix X zStar D * colMat b1 b2 with hB
  have hdetB : B.det = (-1) * (D : ℤ) := by
    rw [hB, Matrix.det_mul, h2.1 X zStar D, det_colMat, hdet]; ring
  unfold Box.BoxExists
  refine ⟨B, A, A', -1, Or.inr rfl, hdetB, hA1, hA'1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Box.boxConstant; exact hAA
  · unfold Box.boxConstant; exact hA8
  · unfold Box.boxConstant; exact hA'8
  · intro z hz
    obtain ⟨u, hzu, hu1, hu2, hu3⟩ := h2.2 X zStar D Y Ct hY z hz
    have hl : |(u.1 : ℝ)| ≤ Ct * Y := by
      simp only [Box.latticePoint] at hu1
      rw [abs_div, abs_of_pos hY0, div_le_iff₀ hY0] at hu1; exact hu1
    have hh : |(u.2 : ℝ) + (u.1 : ℝ) * Box.alpha X zStar D| ≤ 16 := by
      simp only [Box.latticePoint] at hu2 hu3
      rw [abs_le]; constructor <;> linarith
    obtain ⟨k1, k2, hk, hk1, hk2⟩ := hcov u hl hh
    refine ⟨(k1, k2), ?_, hk1, hk2⟩
    rw [hzu, hB, act_mul, act_colMat, ← hk]
  · intro k l
    exact h1 B D (-1) hD hdetB k l

theorem root (h1 : BoxPieces.DetIdentity) (h2 : BoxPieces.StripTransport) (h3 : L2.Main) :
    Box.B1 := by
  unfold Box.B1
  refine ⟨fun X zStar Y Ct D hY hCt hD hFT => first h1 h2 h3 X zStar Y Ct D hY hCt hD hFT, ?_⟩
  intro X k s Ct D hY hCt hD hT1 hOm hlo hhi
  apply first h1 h2 h3 X (Reg.pos s) k.Y Ct D hY hCt hD
  unfold Box.FirstTest
  intro ell h1' h2'
  exact hT1 D hOm hlo hhi ell h1' h2'

end BoxRootL2
