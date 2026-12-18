import BCCInverse
import AuditMS
import Estimate732

/-!
# Möbius bounds including height zero for nonprincipal characters

Sections of this file are modified from Scott D. Hughes,
chowla-shifted-primes-lean v1.0.0, CoreCompRv752.lean and MsttAssembly750.lean.
Copyright 2026 Scott D. Hughes, licensed under Apache 2.0 (see NOTICE).
The strong inverse estimate replaces the two explicit zero-region inputs.
Nonprincipality removes the height restriction and gives the primitive
character estimate, so no independent Siegel--Walfisz input is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace BCC.Mobius
open ArcsMS ArcsMSCore ArcsMSChain Complex Finset

theorem mu (h : DirichletLNonvanishingRightOfHalf) : ArcsMS.MuPNT := by
  intro A hA
  obtain ⟨C,X0,hC,H⟩ := Growth.invAt h A hA
  obtain ⟨K,X1,hb⟩ := AuditMS.n79 A 5 C X0 hA (by norm_num) hC H AuditMS.n81
  exact AuditMS.n77 A K X1 hA hb

/-- A version of the contour argument at t=0 for nonprincipal characters. -/
theorem nonprincipal (hgrh : DirichletLNonvanishingRightOfHalf) (A : ℝ) (hA : 0 < A) :
    ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → (q : ℝ) ≤ Real.log X ^ A → ‖pre χ 0 X‖ ≤ K * X * Real.log X ^ (-A) := by
  obtain ⟨C,X0,hC,hInv⟩ := Growth.strong hgrh A hA
  let C1 : ℝ := 5
  obtain ⟨K,XP,hP⟩ := AuditMS.n65 A 1 C1 C hA zero_lt_one le_rfl (by norm_num [C1]) hC
  refine ⟨K,max X0 (max XP 3),?_⟩
  intro X hX q hqNZ χ hχ hq
  obtain ⟨hX0,h⟩ := max_le_iff.mp hX
  obtain ⟨hXP,h3⟩ := max_le_iff.mp h
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let t : ℝ := 0
  let y : ℝ := X
  obtain ⟨_hX3, _hXa, hy1', hh0, hh1, hT0, hTX, _hTT1, hα1, hα2, hσ34, hσ1, herr⟩ :=
    hP X hXP q hq1 hq y (by rw [Real.rpow_one]; dsimp [y]; linarith)
      (by rw [Real.rpow_one]; dsimp [y]; linarith)
  have hy0 : 0 < y := by linarith
  have hσα : sig1 q X ≤ alp y := by linarith
  have hσpos : 0 < sig1 q X := by linarith
  have height : ∀ v : ℝ, |v| ≤ Tp A C1 X → |v + t| ≤ 2 * X := by
    intro v hv
    rw [show t = 0 by rfl,add_zero]
    linarith

  have bnd : ∀ u v : ℝ, sig1 q X ≤ u → |v| ≤ Tp A C1 X →
      ‖invL χ t ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.log X ^ C1 := by
    intro u v hu hv
    have hhi := height v hv
    have key := hInv X hX0 q χ hq u (v + t) hu (.inl hχ) hhi
    have e : (u : ℂ) + (v : ℂ) * I + (t : ℂ) * I = (u : ℂ) + ((v + t : ℝ) : ℂ) * I := by
      push_cast; ring
    unfold invL
    rw [e]
    exact key.2
  -- P3: membership in the closed rectangle.
  have hRect : ∀ s ∈ (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)),
      sig1 q X ≤ s.re ∧ |s.im| ≤ Tp A C1 X := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, abs_le.mpr hs.2⟩
  -- P3 / n59: holomorphy on the rectangle (nonvanishing from InvLAt, pole excluded by nonprincipality).
  have hDiff : DifferentiableOn ℂ (invL χ t)
      (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)) := by
    apply AuditMS.n59 q χ t
    intro s hs
    obtain ⟨hre, him⟩ := hRect s hs
    have hhi := height s.im him
    have key := hInv X hX0 q χ hq s.re (s.im + t) hre (.inl hχ) hhi
    have e : s + (t : ℂ) * I = (s.re : ℂ) + ((s.im + t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    exact ⟨Or.inr hχ,key.1⟩
  -- P4: the nine applications.
  obtain ⟨hcont, hM⟩ := AuditMS.n56 q χ t (alp y) hα1
  have e1 := AuditMS.n52 q χ t (hp A X) y hh0 hy0
  have e2 := AuditMS.n55 q χ t (alp y) (hp A X) y hα1 hα2 hh0 hh1 hy0
  have e3 := AuditMS.n57 (invL χ t) (alp y) (hp A X) y (Tp A C1 X) (1 + 1 / (alp y - 1))
    (by linarith) hα2 hh0 hh1 hy0 hT0 hcont hM
  have e4 := AuditMS.n58 (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) hσpos hσα hh0 hy0 hT0.le hDiff
  have e5 := AuditMS.n61 (invL χ t) (sig1 q X) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 (by linarith) hh0 hh1 hy0 hT0.le
    (fun v hv1 hv2 => bnd (sig1 q X) v le_rfl (abs_le.mpr ⟨hv1, hv2⟩))
  have e6 := AuditMS.n63 (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 hσα hα2 hh0 hh1 hy1'
    (fun x hx1 _ => ⟨bnd x (-(Tp A C1 X)) hx1 (by rw [abs_neg, abs_of_pos hT0]),
                     bnd x (Tp A C1 X) hx1 (by rw [abs_of_pos hT0])⟩)
  rw [← e2] at e3
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- P5: the four error terms sum to `err` exactly (by definition of `err`).
  have hfin : ‖pre χ t y‖ ≤
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y :=
    CoreCompRv752.assemble _ _ _ _ _ _ _ _ _ _ _ hc e1 e3 e4 e5 e6
  -- P6.
  exact hfin.trans herr

/-- Primitive-character saving. When the modulus is too large for the
uniform contour argument the square-root allowance alone suffices. -/
theorem primitive (h : DirichletLNonvanishingRightOfHalf) : ArcsMS.SWIK := by
  intro A hA
  obtain ⟨K,X1,H⟩ := nonprincipal h (A+A) (by linarith)
  let M := max X1 (Real.exp 1)
  let C := max (max K 1) (Real.log M ^ A)
  refine ⟨C,?_⟩
  intro q χ hq hp x hx
  have : NeZero q := ⟨by omega⟩
  have hχ : χ ≠ 1 := by
    intro heq
    rw [heq, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    omega
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hs : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq'
  have hK : K ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hC : 1 ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hC' : 0 ≤ C := by linarith
  have hCs : C ≤ C * Real.sqrt q := le_mul_of_one_le_right hC' hs
  have hxp : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have eq : (∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      pre χ 0 x := by
    simp only [pre,mc,ofReal_zero,zero_mul,neg_zero,cpow_zero,mul_one]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [eq]
  have trivial : Real.log x ^ A ≤ C * Real.sqrt q →
      ‖pre χ 0 x‖ ≤ C * Real.sqrt q * x * Real.log x ^ (-A) := by
    intro hlx
    have htr : ‖pre χ 0 x‖ ≤ x := by
      simp only [pre,mc,ofReal_zero,zero_mul,neg_zero,cpow_zero,mul_one]
      exact PrimProbe732.sum_trivial q (by omega) χ x hxp.le
    refine htr.trans ?_
    rw [Real.rpow_neg hl.le,← div_eq_mul_inv, le_div_iff₀ (by positivity),mul_comm x]
    exact mul_le_mul_of_nonneg_right hlx hxp.le
  rcases le_or_gt M x with hm | hm
  · rcases le_or_gt (q:ℝ) (Real.log x ^ (A+A)) with hqsmall | hqbig
    · have hl1 : 1 ≤ Real.log x := by
        have he := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hm)
        rwa [Real.log_exp] at he
      refine (H x ((le_max_left ..).trans hm) q χ hχ hqsmall).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hK.trans hCs) hxp.le)
        (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)) (by positivity) (by positivity)
    · apply trivial
      rw [Real.rpow_add hl, ← sq] at hqbig
      exact (Real.le_sqrt_of_sq_le hqbig.le).trans (le_mul_of_one_le_left (by positivity) hC)
  · exact trivial ((Real.rpow_le_rpow hl.le (Real.log_le_log hxp hm.le) hA.le).trans
      ((le_max_right ..).trans hCs))

/-- Combine the high- and low-height estimates and use partial summation. -/
theorem mstt (h : DirichletLNonvanishingRightOfHalf) : ArcsMS.MsttBody := by
  intro α A hα hα1 hA
  obtain ⟨C,X0,hC,HI⟩ := Growth.invAt h A hA
  let C1 : ℝ := 5
  have hSW := primitive h
  have hMu := mu h
  obtain ⟨KC, XC, HC⟩ := AuditMS.n68 A α (max C1 0) (max C 1) (max X0 3)
    hA hα hα1 (le_max_right _ _) (le_trans zero_le_one (le_max_right _ _))
    (MsttAssembly750.invLAt_pos HI)
  obtain ⟨KS, XS, HS⟩ := AuditMS.n72 hSW hMu A α (2 * A + max C1 0 + 2)
    hA hα hα1 (by positivity)
  let K : ℝ := max (max KC KS) 0
  refine ⟨3 * K, max (max XC XS) (max 3 (Real.exp (Real.log 2 / α))), ?_⟩
  intro X hX q χ hq0 hq t ht a b ha hb
  have hXC : XC ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hXS : XS ≤ X := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX
  have hXe : Real.exp (Real.log 2 / α) ≤ X :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX
  have hXp : 0 < X := by linarith
  have hN : (2 : ℝ) ≤ X ^ α := by
    rw [Real.rpow_def_of_pos hXp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log X * α) := Real.exp_le_exp.mpr (by
        have hl := Real.log_le_log (Real.exp_pos _) hXe
        rw [Real.log_exp] at hl
        have := (div_le_iff₀ hα).mp hl
        nlinarith)
  have hE : 0 ≤ Real.log X ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKC : KC ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKS : KS ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hpref : ∀ u : ℝ, X ^ α / 2 ≤ u → u ≤ 2 * X ^ α →
      ‖pre χ t u‖ ≤ K * u * Real.log X ^ (-A) := by
    intro u hu hu2
    have hu0 : 0 ≤ u := by linarith
    rcases le_or_gt |t| (T1p A (max C1 0) X) with hsmall | hlarge
    · exact (HS X hXS q χ hq0 hq t hsmall u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKS hu0) hE)
    · have : NeZero q := ⟨by omega⟩
      exact (HC X hXC q χ hq t hlarge ht u hu hu2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hu0) hE)
  have H := AuditMS.n70 q χ t (X ^ α) K (Real.log X ^ (-A)) hN hK0 hE hpref a b ha hb
  have heq : (X ^ α) ^ (1 / 2 : ℝ) = X ^ (α / 2) := by
    rw [← Real.rpow_mul hXp.le]
    congr 1
    ring
  simpa only [heq, mul_assoc] using H

end BCC.Mobius
